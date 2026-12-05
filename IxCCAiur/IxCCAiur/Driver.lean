import IxCCAiur.Progress
import IxCCAiur.CompiledCert
import IxCCAiur.ParamsEntryShape
import IxCCAiur.RecursiveEntry
import IxCCAiur.AggrRangeABI
import IxCCAiur.TypedWorld
import IxCCAiur.InlineFuse
import IxCCAiur.GuessLower
import IxCCAiur.PartialEval
import IxCCAiur.FieldLower
import IxCCAiur.GoldilocksLimbMul
import IxCCAiur.CompressionIntrinsics
import IxCCAiur.KernelPrimLink
import IxCCAiur.BytesPrimLink
import IxCCAiur.CodecPrimLink
import IxCCAiur.ContainerPrimLink
import IxCCAiur.BigNatLower
import IxCCAiur.BigNatFragment
import IxCCAiur.FuelErase
import IxCCAiur.DeadFieldErase
import IxCCAiur.DeadJpErase
import IxCCAiur.SplitFastpath
import IxCCAiur.PolyFunSpecialize
import IxCCAiur.Hints
import IxCC.Compile
import IxCC.Recheck.RunFir
import IxCC.Recheck.Produce
import IxCC.Src.AutoHints
import IxCC.Fir.Proof.Lang
import Aiur.Optimized.DegreeBudget
import Aiur.Trace.Export
import Aiur.Artifact

/-! # From a closure to a prover package

The steps the executable `ixcc-aiur` runs (`IxCCAiur.Main`), as functions:

```text
.ixe + equations ─Recheck.ingress→ Src.Program ─Recheck.produce→ certificate
                 ─Recheck.runFir→ Fir.Program ─Lower.lowerModule→ module Prog
                 ─Lower.linkedProgram (the UInt64 library)→ Aiur.Modules.Program
                 ─Aiur.Modules.prepare→ the prepared source (what the theorems quantify over)
                 ─compileOptimized, Trace.exportPlan→ circuits
                 ─Aiur.Artifact.execution→ an execution package (.ixa) for one invocation
```

The producer (`Recheck.produce`) is untrusted, as everywhere: `runFir` re-runs
the front half on its certificate. The package is what the Rust development
driver proves (`crates/aiur/examples/ixcc_prove.rs`); it carries no hint data,
the host answers the channels (`IxCCAiur.Hints`).

`worldReport` evaluates `World.checkWorld` on the prepared source: it is the
hypothesis `hw` of `Claim.accepted_nat_backward` and of the `fib` instance,
computed here natively for the program a package is written for, not
re-checked by the kernel. `aiurRun` evaluates an entry on Formal Aiur's
fuelled evaluator, whose successful runs are source derivations
(`Aiur.Modules.Prepared.run_spec`), and `firRun` is the compiler's
`Fir.firRun`; `main` writes a package only when the world check holds and the
two agree. -/

namespace IxCC.AiurBackend.Driver

open IxCC.AiurBackend.Lower IxCC.AiurBackend.Gadgets

abbrev F := Aiur.Library.U32.Goldilocks.F

def modulus : Nat := Aiur.Library.U32.Goldilocks.modulus

/-- Target prime field for typed compilation and `.ixa` export. -/
inductive FieldTarget where
  | goldilocks
  | bn254
  | bls12381
  deriving BEq, DecidableEq, Repr, Inhabited

def FieldTarget.label : FieldTarget → String
  | .goldilocks => "goldilocks"
  | .bn254 => "bn254"
  | .bls12381 => "bls12-381"

def FieldTarget.modulus : FieldTarget → Nat
  | .goldilocks => FieldLower.goldilocksModulus
  | .bn254 => FieldLower.bn254Modulus
  | .bls12381 => FieldLower.bls12381Modulus

def FieldTarget.isWide : FieldTarget → Bool
  | .goldilocks => false
  | .bn254 | .bls12381 => true

def FieldTarget.parse? : String → Option FieldTarget
  | "goldilocks" => some .goldilocks
  | "bn254" => some .bn254
  | "bls12-381" | "bls12381" => some .bls12381
  | _ => none

/-- Wave-4 compression-verifier options: custom entry-point aliasing, unit-returning
`--assert-ok` ABI adapter, emulated Goldilocks linking, BLAKE3 library linking, and
checked witness-stream I/O (`StarkIO` / `KzgIO`). -/
structure CompressionOptions where
  entryName : Option String := none
  assertOk : Bool := false
  emulateGoldilocks : Bool := false
  linkBlake3 : Bool := false
  witnessIO : Bool := false
  fastGoldilocksLimbs : Bool := false
  fastGoldilocksAdd : Bool := false
  bigNatProofFragment : Bool := false
  deriving BEq, DecidableEq, Repr, Inhabited

def CompressionOptions.hasNonDefault (c : CompressionOptions) : Bool :=
  c.entryName.isSome || c.assertOk || c.emulateGoldilocks || c.linkBlake3 || c.witnessIO || c.fastGoldilocksLimbs || c.fastGoldilocksAdd || c.bigNatProofFragment

def CompressionOptions.toLinkConfig (c : CompressionOptions)
    (aliasSpec? : Option CompressionIntrinsics.AliasSpec := none) :
    CompressionIntrinsics.LinkConfig :=
  { emulateGoldilocks := c.emulateGoldilocks
    linkBlake3 := c.linkBlake3
    witnessIO := c.witnessIO
    aliasSpec? := aliasSpec? }

/-- Extract Ixon addresses carrying an explicit `@[circuit_intrinsic "..."]`
directive so ANF inlining preserves their function boundaries for `FieldLower`. -/
def intrinsicAddresses (sched : Schedule.CircuitSchedule) : List Ixon.Address :=
  (sched.byAddress.filter fun (_, fs) => fs.intrinsic.isSome).map Prod.fst

/-- Extract Ixon addresses carrying an explicit `@[circuit_inline]` (`InlinePolicy.always`)
directive so the front end can forward them as unfolding inline hints. -/
def inlineAddresses (sched : Schedule.CircuitSchedule) : List Ixon.Address :=
  (sched.byAddress.filter fun (_, fs) => fs.inline == .always).map Prod.fst

/-- Ixon addresses whose schedule says `inline := never` (`@[circuit_noinline]`). With
`ixcc-aiur --front-noinline` (or automatically when §7 embedded metadata is loaded)
they are added to the front half's ANF `noInline` set as well, so the boundary holds
before typed lowering too. Without it, the ANF inliner may still inline small
`@[circuit_noinline]` functions, and a branching one inlined in a non-tail position
duplicates the code after it once per branch. Inlining is a front-half budget decision
that the recheck certifies either way, so this changes only the program's shape. -/
def noInlineAddresses (sched : Schedule.CircuitSchedule) : List Ixon.Address :=
  (sched.byAddress.filter fun (_, fs) => fs.inline == .never).map Prod.fst

/-- Remove the `intrinsic` binding of every schedule entry whose binding name starts with one
of `prefixes` (`ixcc-aiur --drop-intrinsics`): the function is then compiled from its body
instead of being linked to a library chip, and it is no longer an intrinsic boundary for the
front half. Returns the schedule and the binding names removed. -/
def dropIntrinsics (prefixes : List String) (s : Schedule.CircuitSchedule) :
    Schedule.CircuitSchedule × List String :=
  if prefixes.isEmpty then (s, [])
  else
    let hit : String → Bool := fun nm => prefixes.any fun p => nm.startsWith p
    let strip : Schedule.FnSchedule → Schedule.FnSchedule := fun fs =>
      match fs.intrinsic with
      | some nm => if hit nm then { fs with intrinsic := none } else fs
      | none => fs
    let named : Schedule.FnSchedule → Option String := fun fs =>
      match fs.intrinsic with
      | some nm => if hit nm then some nm else none
      | none => none
    let dropped :=
      (s.byAddress.filterMap fun x => named x.2) ++ (s.byFun.filterMap fun x => named x.2)
    ({ s with
        byAddress := s.byAddress.map fun x => (x.1, strip x.2)
        byFun := s.byFun.map fun x => (x.1, strip x.2) }, dropped)

/-- Default maximum `.ixe` closure byte budget (128 MiB) for large closures such as `IxCK`. -/
def defaultMaxIxeBytes : Nat := 128 * 1024 * 1024

/-- Default maximum `.ixe` object/constant table entry count (matching `admissionLimitsFor`). -/
def defaultMaxIxeEntries : Nat := 65536

/-- Default maximum `.ixe` single-object byte budget (8 MiB, accommodating large mutual blocks). -/
def defaultMaxIxeObjectBytes : Nat := 8 * 1024 * 1024

/-- Default maximum `.ixe` single-constant sharing-table entry count (matching `defaultMaxIxeEntries`). -/
def defaultMaxIxeSharing : Nat := 65536

/-- Kernel admission limits scaled to `maxIxeBytes` so large closures decode and admit
cleanly without modifying `IxCC` core defaults. -/
def admissionLimitsFor (maxIxeBytes : Nat := defaultMaxIxeBytes) : Ix.Kernel.Admission.Limits :=
  { Src.KernelFront.defaultLimits with
    maxRecords := max Src.KernelFront.defaultLimits.maxRecords defaultMaxIxeEntries
    maxBlobs := max Src.KernelFront.defaultLimits.maxBlobs defaultMaxIxeEntries
    maxRecordBytes := max Src.KernelFront.defaultLimits.maxRecordBytes defaultMaxIxeObjectBytes
    maxTotalBytes := max Src.KernelFront.defaultLimits.maxTotalBytes maxIxeBytes }

/-- Front-end ingress and ANF producer budget options. All fields affect only untrusted
ingress limits and producer optimization budgets (never `Recheck.runFir` soundness). -/
structure FrontOptions where
  maxIxeBytes : Nat := defaultMaxIxeBytes
  maxIxeEntries : Nat := defaultMaxIxeEntries
  maxObjectBytes : Nat := defaultMaxIxeObjectBytes
  maxSharing : Nat := defaultMaxIxeSharing
  maxBackWork : Nat := 1 <<< 36
  noInlineAddrs : List Ixon.Address := []
  inlineAddrs : List Ixon.Address := []
  anfInlineSize : Option Nat := none
  anfInlineRounds : Option Nat := none
  anfMaxSpecs : Option Nat := none
  bigNatProofFragment : Bool := false
  deriving BEq, DecidableEq, Repr, Inhabited
/-- What the front half makes of a closure: the ingested program, the
producer's certificate, and the levels down to Fir. -/
structure Front where
  input : Recheck.Input
  cfg : Recheck.Config
  cert : Recheck.Cert
  levels : Recheck.FrontFir

private def addNoInlineAddrs (cfg : Recheck.Config) (p : Src.Program)
    (addrs : List Ixon.Address) : Recheck.Config :=
  if addrs.isEmpty then cfg
  else
    let extra : List Key.GKey := addrs.filterMap fun a =>
      (p.lookup a).map fun cid => Key.GKey.const cid []
    if extra.isEmpty then cfg
    else {
      cfg with
      budgets := {
        cfg.budgets with
        «inline» := {
          cfg.budgets.«inline» with
          noInline := cfg.budgets.«inline».noInline ++ extra
        }
      }
    }

private def applyFrontOptions (cfg : Recheck.Config) (p : Src.Program)
    (extraNoInline : List Ixon.Address) (opts : FrontOptions) : Recheck.Config :=
  let cfg1 := addNoInlineAddrs cfg p (extraNoInline ++ opts.noInlineAddrs)
  let inl0 := cfg1.budgets.«inline»
  let inl1 := {
    inl0 with
    size := opts.anfInlineSize.getD inl0.size
    rounds := opts.anfInlineRounds.getD inl0.rounds
  }
  let spec0 := cfg1.budgets.spec
  let spec1 := { spec0 with maxSpecs := opts.anfMaxSpecs.getD spec0.maxSpecs }
  { cfg1 with
    budgets := { cfg1.budgets with «inline» := inl1, spec := spec1 }
    maxBackWork := max cfg1.maxBackWork opts.maxBackWork }

private def appendInlineProposals (proposals : Array Src.Proposal)
    (inlineAddrs : List Ixon.Address) : Array Src.Proposal :=
  inlineAddrs.foldl (init := proposals) fun acc addr =>
    if acc.any (fun pr => pr.kind == .inline && pr.subject == addr) then acc
    else acc.push { kind := .inline, subject := addr }

/-- Parse either an address-keyed `ixcc/k1-equations/1` sidecar or a name-keyed
`ix/compile-equations/2` sidecar (resolving names via the `.ixe` metadata table). -/
def parseHintsForEnv (env : Ixon.V3.Env) (equations : Lean.Json) : Except String Src.Hints := do
  let fmt ← match equations.getObjVal? "format" with
    | .ok v => v.getStr?
    | .error e => throw s!"ingress: hints: missing format: {e}"
  if fmt == "ixcc/k1-equations/1" then
    (Src.Hints.ofK1Json equations).mapError fun m => s!"ingress: hints: {m}"
  else if fmt == "ix/compile-equations/2" then
    let namedMap ← (Src.AutoHints.extractNamedMap env).mapError fun m =>
      s!"ingress: hints: {m}"
    if namedMap.isEmpty then
      throw "ingress: hints: 'ix/compile-equations/2' requires a named .ixe closure \
        (supply an 'ixcc/k1-equations/1' sidecar or omit --equations for auto-discovery)"
    let eqArr ← match equations.getObjVal? "equations" with
      | .ok v => v.getArr?
      | .error e => throw s!"ingress: hints: missing equations array: {e}"
    let mut proposals : Array Src.Proposal := #[]
    for e in eqArr do
      let defNm ← (e.getObjVal? "definition" >>= Lean.Json.getStr?).mapError fun m =>
        s!"ingress: hints: equation entry missing definition: {m}"
      let eqNm ← (e.getObjVal? "equation" >>= Lean.Json.getStr?).mapError fun m =>
        s!"ingress: hints: equation entry missing equation: {m}"
      if let (some defAddr, some eqAddr) := (namedMap[defNm]?, namedMap[eqNm]?) then
        proposals := proposals.push {
          kind := .eqn
          subject := defAddr
          theorem? := some eqAddr
          name? := some defNm
        }
    let thmArr ← match equations.getObjVal? "theorems" with
      | .ok v => v.getArr?
      | .error _ => pure #[]
    for t in thmArr do
      let kStr ← (t.getObjVal? "kind" >>= Lean.Json.getStr?).mapError fun m =>
        s!"ingress: hints: theorem entry missing kind: {m}"
      let kind ← (Src.Hints.theoremKind kStr).mapError fun m => s!"ingress: hints: {m}"
      let subjNm ← (t.getObjVal? "subject" >>= Lean.Json.getStr?).mapError fun m =>
        s!"ingress: hints: theorem entry missing subject: {m}"
      let thmNm ← (t.getObjVal? "theorem" >>= Lean.Json.getStr?).mapError fun m =>
        s!"ingress: hints: theorem entry missing theorem: {m}"
      if let (some subjAddr, some thmAddr) := (namedMap[subjNm]?, namedMap[thmNm]?) then
        proposals := proposals.push {
          kind
          subject := subjAddr
          theorem? := some thmAddr
          name? := some subjNm
        }
    return { roots := #[], proposals }
  else
    throw s!"ingress: hints: unsupported format '{fmt}' \
      (expected 'ixcc/k1-equations/1' or 'ix/compile-equations/2')"

/-- Diagnostic summary when `Src.Relevance.checkCanonical` rejects an annotation with
`relevance-S1`: identifies the first failing constants across `okConsts`, `okCtors`,
and `okReached` together with their Lean names from the `.ixe` environment. -/
private def diagnoseRelevanceS1 (cfg : Recheck.Config) (input : Recheck.Input) : String :=
  let (table, _, _) := Src.Table.build cfg.table input.program input.hints.proposals
  let p0 := { input.program with table }
  match input.kernel.annotateChecked p0 with
  | .error m => s!" (diag annotate: {m})"
  | .ok ann =>
    match Src.Relevance.install p0 ann with
    | .error m => s!" (diag install: {m})"
    | .ok p1 =>
      match Src.Relevance.check p1 ann with
      | .error _ => ""
      | .ok ch =>
        let addrToName : Std.HashMap Ixon.Address String :=
          match Src.AutoHints.extractNamedMap input.env with
          | .ok nmMap => nmMap.fold (init := {}) fun m nm a => m.insert a nm
          | .error _ => {}
        let labelOf (c : Src.CId) : String :=
          let a := p1.addr c
          match addrToName[a]? with
          | some nm => s!"{nm} (cid={c})"
          | none => s!"cid={c} ({p1.short c})"
        let badConsts := ann.consts.toList.filterMap fun (c, cr) =>
          match p1.decl? c with
          | some d =>
            let (ps, res) := Src.Relevance.Check.Canonical.classifyTelescope p1 [] (d.type.piCount + 1) d.type
            let okPrim := match p1.table.resolveOf c with
              | some (.prim op) => cr.result == .rel && cr.params == List.replicate op.arity .rel
              | some (.word _ op _) => cr.result == .rel && cr.params == List.replicate op.arity .rel
              | _ => true
            let okLen := cr.params.length == ps.length
            let okParams := (cr.params.zip ps).all fun (actual, (b, exp)) =>
              Src.Relevance.Check.Canonical.tagOk b exp false actual
            let okRes := match res with | some e => cr.result == e | none => cr.result == .rel
            if okPrim && okLen && okParams && okRes then none
            else some s!"const:{labelOf c}[prim={okPrim},len={okLen}({cr.params.length}/{ps.length}),params={okParams},res={okRes}]"
          | none => some s!"const:{labelOf c}[missing]"
        let badCtors := ann.ctors.toList.filterMap fun (c, kr) =>
          match p1.decl? c with
          | some (.ctor _ _ _ _ np nf ty) =>
            let (ps, _) := Src.Relevance.Check.Canonical.classifyTelescope p1 [] (ty.piCount + 1) ty
            let flds := ps.drop np
            let okWithConst := match ann.constRel? c with
              | some cr => (cr.params.drop np).map Src.Relevance.FieldClass.ofRel == kr.fields
              | none => true
            let ok := okWithConst && kr.fields.length == nf && flds.length == nf &&
              (kr.fields.zip flds).all fun (actual, (b, exp)) =>
                actual != .proof .never &&
                  if b.isErased then actual.alwaysDropped
                  else match exp with
                    | some e => actual == Src.Relevance.FieldClass.ofRel e
                    | none => actual == .keep
            if ok then none else some s!"ctor:{labelOf c}"
          | _ => some s!"ctor:{labelOf c}[non-ctor]"
        let badReached := ch.reached.filterMap fun c =>
          match ann.constRel? c with
          | none => some s!"reached:{labelOf c}[no-constRel]"
          | some _ =>
            let ruleTerms : List Src.Term := match p1.decl? c with
              | some (.recr _ _ _ _ _ _ _ _ rules _) => rules.map (·.rhs)
              | _ => []
            let okBodies := (Src.Relevance.Check.Canonical.runBodies p1 c).all fun (_, t) =>
              Src.Relevance.Check.Canonical.checkTermBinders p1 ann [] t []
            let okRules := ruleTerms.all fun t =>
              Src.Relevance.Check.Canonical.checkTermBinders p1 ann [] t []
            if okBodies && okRules then none
            else some s!"reached:{labelOf c}[bodies={okBodies},rules={okRules}]"
        let items := (badConsts.take 5) ++ (badCtors.take 5) ++ (badReached.take 5)
        if items.isEmpty then ""
        else s!" [diag: consts={badConsts.length} ctors={badCtors.length} reached={badReached.length}; " ++
          ", ".intercalate items ++ "]"

/-- Diagnostic summary when `Src.admit` rejects constants (e.g. `admit: opaque`):
lists each diagnostic's code, full 64-hex Ixon address, Lean name from `.ixe`, and named call path. -/
private def diagnoseAdmit (cfg : Recheck.Config) (input : Recheck.Input) : String :=
  let (table, _, _) := Src.Table.build cfg.table input.program input.hints.proposals
  let p0 := { input.program with table }
  match input.kernel.annotateChecked p0 with
  | .error _ => ""
  | .ok ann =>
    match Src.Recheck.annotation p0 ann with
    | .error _ => ""
    | .ok (src, _) =>
      let addrToName : Std.HashMap Ixon.Address String :=
        match Src.AutoHints.extractNamedMap input.env with
        | .ok nmMap => nmMap.fold (init := {}) fun m nm a => m.insert a nm
        | .error _ => {}
      match Src.admit src (fun a => addrToName[a]?) cfg.admit with
      | .ok _ => ""
      | .error diags =>
        let items := diags.toList.take 8 |>.map fun d =>
          let addrStr := match d.addr with
            | some a =>
              let nm := (addrToName[a]?).getD "?"
              s!"{nm}({toString a})"
            | none => "?"
          let pathStr :=
            if d.path.isEmpty then ""
            else
              let names := d.path.map fun pa => (addrToName[pa]?).getD (toString pa)
              s!" via {" -> ".intercalate names}"
          s!"[{d.code}] {addrStr}{pathStr}"
        if items.isEmpty then ""
        else s!" [admit-diag({diags.size}): {"; ".intercalate items}]"

/-! ## Untrusted Dictionary-Specializing ANF Certificate Producer

`Anf.Specialize.produce` only emits specialization decisions for self-recursive callees,
leaving large non-self-recursive monad-polymorphic functions (e.g. `Ix.Kernel.Core` bodies
parameterized by `[Monad m] [MonadExcept ...]`) unspecialized when they are too large to
inline into recursive callers. Because the verified recheck pass `Anf.Specialize.run`
checks `fixedOk` (vacuously true for non-self-recursive callees), emitting specialization
decisions for non-self-recursive callees receiving known closure/dictionary arguments
produces an ordinary `Recheck.Cert` that `Recheck.runFir` checks with zero TCB change. -/

private def gkeyLabel (src : Src.Program) (addrToName : Std.HashMap Ixon.Address String) :
    Key.GKey → String
  | .const c _ => (addrToName[src.addr c]?).getD s!"cid={c}"
  | .byName c _ => s!"byName:{(addrToName[src.addr c]?).getD s!"cid={c}"}"
  | .recStar c _ => s!"rec*:{(addrToName[src.addr c]?).getD s!"cid={c}"}"
  | .wrapper _ _ => "wrapper"
  | .spec g _ => s!"spec({gkeyLabel src addrToName g})"
  | .worker g _ => s!"worker({gkeyLabel src addrToName g})"
  | .lam g path => s!"lam({gkeyLabel src addrToName g},{path})"
  | .dispatch n => s!"dispatch({n})"
  | .entry g n => s!"entry({gkeyLabel src addrToName g},{n})"

private def preShrinkParams : Anf.Shrink.Params := { caseOfCase := 8, smallJoin := 2 }

private def isRawRecStarKey : Key.GKey → Bool
  | .recStar .. => true
  | _ => false

private def isRecStarKey : Key.GKey → Bool
  | .recStar .. => true
  | .spec g _ | .worker g _ | .entry g _ => isRecStarKey g
  | _ => false

private def gkeyTag (k : Key.GKey) : String :=
  toString (Anf.Defun.gkeyCode k)

private def liveGlobals (P : Anf.Program) : Src.NatMap Unit :=
  let total := P.globalList.foldl (fun n (_, gd) => n + gd.body.refs.length) 0
  Anf.Prune.reach P (P.size + total + P.roots.length + 1) P.roots .leaf

private def liveFirstOrder (P : Anf.Program) (live : Src.NatMap Unit) : Bool :=
  P.globalList.all fun (g, gd) =>
    !live.contains g || !Anf.Inline.hasFnOrApp gd.body

/-- Compact diagnostic summary of an ANF program when `produceAnfDictSpec` / `produceClosures`
fails a budget check (`defun.budget` or `backWork`): reports global/ctor/node counts, `backWork`,
residual escaping globals and lifted lambda parents (by Lean name), and heaviest `backWork` globals. -/
private def diagnoseAnfFailure (input : Recheck.Input) (src : Src.Program)
    (steps : List Anf.Pipeline.Step) (P : Anf.Program) (postOut? : Option Anf.Program)
    (backCap : Nat := Anf.maxBackWork) : String := Id.run do
  let addrToName : Std.HashMap Ixon.Address String :=
    match Src.AutoHints.extractNamedMap input.env with
    | .ok nmMap => nmMap.fold (init := {}) fun m nm a => m.insert a nm
    | .error _ => {}
  let ctors := P.ctors.length
  let mut totalNodes := 0
  let mut bwItems : Array (Nat × String) := #[]
  for (_, gd) in P.globalList do
    let n := gd.body.nodesUpTo Anf.maxGlobalNodes
    let cw := Anf.Exp.caseWorkGo (n + 1) [gd.body] 0
    let w := n * n + (n + cw) * (ctors + 1)
    totalNodes := totalNodes + n
    bwItems := bwItems.push (w, s!"{gkeyLabel src addrToName gd.key}(n={n},cw={cw},w={w})")
  let topBw := (bwItems.qsort fun a b => a.1 > b.1).toList.take 5 |>.map Prod.snd
  let bw := Anf.backWork P
  let fo := Anf.firstOrder P
  let stepCounts := steps.foldl (init := (0, 0, 0, 0)) fun (s2, s3, s4, sp) st =>
    match st with
    | .shrink _ => (s2 + 1, s3, s4, sp)
    | .inline _ => (s2, s3 + 1, s4, sp)
    | .specialize _ => (s2, s3, s4 + 1, sp)
    | .prune => (s2, s3, s4, sp + 1)
  let base :=
    s!"globals={P.globalList.length} ctors={ctors} nodes={totalNodes} fo={fo} " ++
    s!"bw={bw}/{backCap} steps={steps.length}(P2={stepCounts.1},P3={stepCounts.2.1},P4={stepCounts.2.2.1},pr={stepCounts.2.2.2})"
  let postStr := match postOut? with
    | some Q =>
      s!" postOut(globals={Q.globalList.length},ctors={Q.ctors.length},fo={Anf.firstOrder Q},bw={Anf.backWork Q}/{backCap})"
    | none => ""
  let closureStr :=
    if fo then ""
    else
      let res := Anf.Pipeline.residual P
      match Anf.Defun.globalsGo P P.globalList {} [] [] with
      | .error err =>
        s!" residual(fns={res.fns.length},apps={res.apps.length},globs={res.globs.length}) defunWalkErr={err.render}"
      | .ok (_, acc, _) =>
        let esc := Anf.Defun.escapeSources P acc
        let lifted := Anf.Defun.liftedAt P acc
        let srcs := Anf.Defun.sources P acc
        let nkeys := srcs.foldl (fun n s => n + s.arity) 0
        let disp1 := Anf.Defun.dispNodesUpTo 100000 1 srcs 1
        let dw := Anf.Defun.dispatchWork P acc.maxApp nkeys
        let topEsc := (esc.toArray.qsort fun a b => a.arity > b.arity).toList.take 8 |>.map fun s =>
          s!"{gkeyLabel src addrToName s.key}/{s.arity}"
        let lamParents : Std.HashMap String (Std.HashSet String × Nat × Nat) :=
          lifted.foldl (init := {}) fun m (_, l) =>
            let (pLbl, pId) := match l.key with
              | .lam pk _ => (gkeyLabel src addrToName pk, gkeyTag pk)
              | k => (gkeyLabel src addrToName k, gkeyTag k)
            let (pids, cnt, keys) := (m[pLbl]?).getD ({}, 0, 0)
            m.insert pLbl (pids.insert pId, cnt + 1, keys + l.ps.length)
        let topLam := (lamParents.toList.toArray.qsort fun a b => a.2.2.2 > b.2.2.2).toList.take 16 |>.map fun (k, (pids, cnt, keys)) =>
          s!"{k}({pids.size}g,fns={cnt},keys={keys})"
        let fnsRanked := (res.fns.filterMap fun gid =>
          (P.global? gid).map fun gd =>
            let (fnCnt, appCnt, _) := Anf.Pipeline.countFn gd.body
            (fnCnt, appCnt, gd)).toArray.qsort fun a b => a.1 > b.1
        let resProbe := (fnsRanked.toList.take 6).map fun (fnCnt, appCnt, gd) =>
          let n := gd.body.nodesUpTo Anf.maxGlobalNodes
          let sh := match Anf.Shrink.round P preShrinkParams gd with
            | .ok (_, f) => if f.total > 0 then s!"fires={f.total},w={f.work}" else "fixed"
            | .error err => s!"err:{err}"
          let sites := (gd.body.sites.foldl (init := ((.leaf : Src.NatSet), ([] : List Anf.GlobalId)))
            fun (seen, acc) g => if seen.contains g then (seen, acc) else (Src.NatSet.insert seen g, g :: acc)).2.reverse
          let siteInfo := (sites.filterMap fun g =>
            (P.global? g).map fun gdg =>
              let gn := gdg.body.nodesUpTo 8193
              let ho := Anf.Inline.hasFnOrApp gdg.body
              let rank := (if ho then 100000 else 0) + gn
              (rank, s!"{gkeyLabel src addrToName gdg.key}(n={gn},ho={ho},rs={isRecStarKey gdg.key})")).toArray.qsort (fun a b => a.1 > b.1)
            |>.toList.take 4 |>.map Prod.snd
          s!"{gkeyLabel src addrToName gd.key}(n={n},fns={fnCnt},apps={appCnt},sh={sh},calls=[{",".intercalate siteInfo}])"
        s!" maxApp={acc.maxApp} nkeys={nkeys} disp1={disp1}/{Anf.maxGlobalNodes} dw={dw}/{backCap} " ++
        s!"esc={esc.length} lifted={lifted.length} residual(fns={res.fns.length},apps={res.apps.length},globs={res.globs.length}) " ++
        s!"topEsc=[{", ".intercalate topEsc}] topLam=[{", ".intercalate topLam}] resProbe=[{", ".intercalate resProbe}]"
  return s!" [anf-diag: {base}{postStr}{closureStr} topBw=[{", ".intercalate topBw}]]"

private def defHasClosure (defs : Src.NatMap Anf.Specialize.Def) :
    Nat → Anf.Specialize.Def → Bool
  | 0, _ => false
  | _, .glob _ => true
  | _, .fn .. => true
  | _, .pap .. => true
  | fuel + 1, .con _ fs =>
    fs.any fun o => match o with
      | .lvl l => defHasClosure defs fuel ((defs.get? l).getD .blank)
      | _ => false
  | _, _ => false

private def defHasLocalFn (defs : Src.NatMap Anf.Specialize.Def) :
    Nat → Anf.Specialize.Def → Bool
  | 0, _ => false
  | _, .fn .. => true
  | fuel + 1, .pap fl _ _ _ as =>
    defHasLocalFn defs fuel ((defs.get? fl).getD .blank) ||
    as.any fun o => match o with
      | .lvl l => defHasLocalFn defs fuel ((defs.get? l).getD .blank)
      | _ => false
  | fuel + 1, .con _ fs =>
    fs.any fun o => match o with
      | .lvl l => defHasLocalFn defs fuel ((defs.get? l).getD .blank)
      | _ => false
  | _, _ => false

private def defIsSharedOrDict (defs : Src.NatMap Anf.Specialize.Def) :
    Nat → Anf.Specialize.Def → Bool
  | 0, _ => false
  | _, .glob _ => true
  | _, .con _ _ => true
  | fuel + 1, .pap fl _ _ _ _ => defIsSharedOrDict defs fuel ((defs.get? fl).getD .blank)
  | _, _ => false

private def atomHasClosure (defs : Src.NatMap Anf.Specialize.Def) (d : Nat) : Anf.Atom → Bool
  | .var i => defHasClosure defs 12 ((defs.get? (d - 1 - i)).getD .blank)
  | _ => false

private def atomHasLocalFn (defs : Src.NatMap Anf.Specialize.Def) (d : Nat) : Anf.Atom → Bool
  | .var i => defHasLocalFn defs 12 ((defs.get? (d - 1 - i)).getD .blank)
  | _ => false

private def atomIsSharedOrDict (defs : Src.NatMap Anf.Specialize.Def) (d : Nat) : Anf.Atom → Bool
  | .var i => defIsSharedOrDict defs 12 ((defs.get? (d - 1 - i)).getD .blank)
  | _ => false

private def atomIsKnownCon (defs : Src.NatMap Anf.Specialize.Def) (d : Nat) : Anf.Atom → Bool
  | .var i => match defs.get? (d - 1 - i) with
    | some (.con _ _) => true
    | _ => false
  | _ => false

private def blankDefs (defs : Src.NatMap Anf.Specialize.Def) (base n : Nat) :
    Src.NatMap Anf.Specialize.Def :=
  (List.range n).foldl (fun m i => m.insert (base + i) .blank) defs

mutual

private def scrutExp (n d : Nat) (acc : Src.NatSet) : Anf.Exp → Src.NatSet
  | .bind _ _ e => scrutExp n (d + 1) acc e
  | .join k _ jb e => scrutExp n d (scrutExp n (d + k) acc jb) e
  | .case x alts dflt =>
    let acc1 := match x with
      | .var i =>
        let lvl := d - 1 - i
        if i < d && lvl < n then Src.NatSet.insert acc lvl else acc
      | _ => acc
    let acc2 := scrutAlts n d acc1 alts
    match dflt with
    | some e => scrutExp n d acc2 e
    | none => acc2
  | .tick e => scrutExp n d acc e
  | .jump .. | .ret _ | .trap => acc

private def scrutAlts (n d : Nat) (acc : Src.NatSet) : List Anf.Alt → Src.NatSet
  | [] => acc
  | .mk _ k b :: rest => scrutAlts n d (scrutExp n (d + k) acc b) rest

end

private def paramScrutinizedMask (gd : Anf.GDef) : List Bool :=
  let n := gd.ps.length
  let hits := scrutExp n n .leaf gd.body
  (List.range n).map hits.contains

mutual

private def collectDictSpecExp (P : Anf.Program) (caller : Anf.GlobalId)
    (defs : Src.NatMap Anf.Specialize.Def) (d : Nat) :
    Anf.Exp → List (Anf.GlobalId × List Bool × List Bool × List Bool × List Bool)
  | .bind c b body =>
    let here := collectDictSpecBind P caller defs d b
    let df := match b with
      | .glob g => if ((P.arity? g).getD 0) > 0 then Anf.Specialize.Def.glob g else .blank
      | .app f as => Anf.Specialize.appDef P (.dispatch 0) 0 d defs f as
      | _ => Anf.Specialize.defOf d defs c b 0
    here ++ collectDictSpecExp P caller (defs.insert d df) (d + 1) body
  | .join n _ jb body =>
    collectDictSpecExp P caller (blankDefs defs d n) (d + n) jb ++
    collectDictSpecExp P caller defs d body
  | .case _ alts dflt =>
    let dCalls := match dflt with
      | some e => collectDictSpecExp P caller defs d e
      | none => []
    collectDictSpecAlts P caller defs d alts ++ dCalls
  | .tick e => collectDictSpecExp P caller defs d e
  | .jump .. | .ret _ | .trap => []

private def collectDictSpecBind (P : Anf.Program) (caller : Anf.GlobalId)
    (defs : Src.NatMap Anf.Specialize.Def) (d : Nat) :
    Anf.Bind → List (Anf.GlobalId × List Bool × List Bool × List Bool × List Bool)
  | .fn ps fb => collectDictSpecExp P caller (blankDefs defs d ps.length) (d + ps.length) fb
  | .call g as =>
    if g == caller then []
    else
      let rawMask := as.map (atomHasClosure defs d)
      if rawMask.any id then
        let strictSharedMask := as.map fun a => atomHasClosure defs d a && !atomHasLocalFn defs d a
        let dictMask := as.map fun a => atomHasClosure defs d a && atomIsSharedOrDict defs d a
        let conMask := as.map (atomIsKnownCon defs d)
        [(g, rawMask, strictSharedMask, dictMask, conMask)]
      else []
  | _ => []

private def collectDictSpecAlts (P : Anf.Program) (caller : Anf.GlobalId)
    (defs : Src.NatMap Anf.Specialize.Def) (d : Nat) :
    List Anf.Alt → List (Anf.GlobalId × List Bool × List Bool × List Bool × List Bool)
  | [] => []
  | .mk _ n b :: rest =>
    collectDictSpecExp P caller (blankDefs defs d n) (d + n) b ++
    collectDictSpecAlts P caller defs d rest

end

private def callSiteCounts (P : Anf.Program) (live : Src.NatMap Unit) : Src.NatMap Nat :=
  P.globalList.foldl (fun m (f, gd) =>
    if live.contains f then
      gd.body.sites.foldl (fun m g => m.insert g (m.getD g 0 + 1)) m
    else m) .leaf

private def extCallerCounts (P : Anf.Program) (live : Src.NatMap Unit) : Src.NatMap Nat :=
  P.globalList.foldl (fun m (f, gd) =>
    if live.contains f then
      let (_, uniq) := gd.body.sites.foldl (init := ((.leaf : Src.NatSet), ([] : List Anf.GlobalId)))
        fun (seen, acc) g =>
          if g == f || seen.contains g then (seen, acc) else (Src.NatSet.insert seen g, g :: acc)
      uniq.foldl (fun m2 g => m2.insert g (m2.getD g 0 + 1)) m
    else m) .leaf

private def binarySearchPrefix {α β : Type} (xs : List α) (tryPrefix : List α → Option β) :
    Option (List α × β) := Id.run do
  if xs.isEmpty then return none
  let mut lo := 0
  let mut hi := xs.length
  let mut best : Option (List α × β) := none
  for _ in [0:20] do
    if lo >= hi then break
    let mid := (lo + hi + 1) / 2
    let pref := xs.take mid
    match tryPrefix pref with
    | some r =>
      lo := mid
      best := some (pref, r)
    | none =>
      hi := mid - 1
  return best

private def callsRecStar (P : Anf.Program) (gd : Anf.GDef) : Bool :=
  gd.body.sites.any fun h =>
    match P.global? h with
    | some gdh => isRecStarKey gdh.key
    | none => false

private def gkeyCId? : Key.GKey → Option Src.CId
  | .const c _ | .byName c _ => some c
  | .spec g _ | .worker g _ | .entry g _ => gkeyCId? g
  | _ => none

private def expReturnsCon (cons : Src.NatSet) (d : Nat) : Anf.Exp → Bool
  | .bind _ (.con _ _) body => expReturnsCon (Src.NatSet.insert cons d) (d + 1) body
  | .bind _ (.atom (.var i)) body =>
    let cons' := if decide (i < d) && cons.contains (d - 1 - i) then Src.NatSet.insert cons d else cons
    expReturnsCon cons' (d + 1) body
  | .bind _ _ body => expReturnsCon cons (d + 1) body
  | .tick e => expReturnsCon cons d e
  | .ret (.var i) => decide (i < d) && cons.contains (d - 1 - i)
  | _ => false

/-- True for small straight-line closure-bearing dictionary builders (`≤ 512` nodes with
`hasFnOrApp`, e.g. `Except.instMonad`, `Except.instMonadExceptOf`, `fueledOps`, `pureFns`,
`instBEq*`) or tiny constructor wrappers (`≤ 16` nodes, e.g. `Except.pure`) that return a
record/constructor directly without `case`/`join`. -/
private def isDictBuilder (gd : Anf.GDef) : Bool :=
  (gd.body.nodesLe 16 || (Anf.Inline.hasFnOrApp gd.body && gd.body.nodesLe 512)) &&
  expReturnsCon .leaf gd.ps.length gd.body

private def atomHasLargeNat : Anf.Atom → Bool
  | .lit (.nat n) => decide (n ≥ natLimit)
  | _ => false

mutual
private def expHasLargeNat : Anf.Exp → Bool
  | .bind _ b body => bindHasLargeNat b || expHasLargeNat body
  | .join _ _ jb body => expHasLargeNat jb || expHasLargeNat body
  | .case x alts dflt =>
    atomHasLargeNat x || altsHasLargeNat alts ||
      match dflt with | some e => expHasLargeNat e | none => false
  | .jump _ as => as.any atomHasLargeNat
  | .ret x => atomHasLargeNat x
  | .tick e => expHasLargeNat e
  | .trap => false

private def bindHasLargeNat : Anf.Bind → Bool
  | .atom a => atomHasLargeNat a
  | .prim _ as | .con _ as | .call _ as => as.any atomHasLargeNat
  | .app f as => atomHasLargeNat f || as.any atomHasLargeNat
  | .fn _ body => expHasLargeNat body
  | .proj _ _ a => atomHasLargeNat a
  | .glob _ => false

private def altsHasLargeNat : List Anf.Alt → Bool
  | [] => false
  | .mk _ _ b :: rest => expHasLargeNat b || altsHasLargeNat rest
end

/-- Inline tiny non-recursive helpers (`≤ 64` nodes) containing a `≥ 2^56` literal
(e.g. `USize.sub` `(2^64 - k) + a`) into their live callers regardless of caller size
so `GuessLower.foldWord64` always sees the enclosing `% 2^64`. -/
private def produceLargeLitInlineRound (B : Anf.Inline.Budgets) (P : Anf.Program) :
    Anf.Inline.Round :=
  let live := liveGlobals P
  let recs := Anf.Inline.recursive P
  let largeInl : Src.NatMap Bool :=
    Src.NatMap.ofList (P.globalList.map fun (g, gd) =>
      let ok :=
        !Anf.Inline.isNoInlineKey B.noInline gd.key &&
        !recs.contains g &&
        !callsRecStar P gd &&
        !P.roots.contains g &&
        gd.body.nodesLe 128 &&
        expHasLargeNat gd.body
      (g, ok))
  P.globalList.filterMap fun (f, gd) =>
    if !live.contains f then none
    else
      let sites : Std.HashSet Anf.GlobalId := gd.body.sites.foldl (·.insert ·) {}
      let refs := (gd.body.refs.foldl (init := (({} : Std.HashSet Anf.GlobalId), ([] : List Anf.GlobalId)))
        fun (seen, acc) g => if seen.contains g then (seen, acc) else (seen.insert g, g :: acc)).2.reverse
      let cs := refs.filter fun g =>
        g != f && largeInl.getD g false && (match P.global? g with
          | some gd' => gd'.ps.isEmpty || sites.contains g
          | none => false)
      if cs.isEmpty then none else some (f, cs.take Anf.Inline.maxCertCallees)

/-- Safe structural inline oracle: inlines CAFs (exposing dictionary constructors such as
`Monad`/`BEq` instances), dictionary builders (`Except.instMonad`, `fueledOps`, `pureFns`),
wrappers, by-name thunks, `@[circuit_inline]` directives (`forceInlineCIds`, up to `4096` nodes),
tiny `≥ 2^56` arithmetic helpers (`≤ 64` nodes), small bodies (`≤ B.size`), single-call-site
non-recursive helpers (`≤ 2048`), and bounded higher-order helpers (`≤ hoCap`) without blowing up
`maxProgramNodes` on large multi-use `hasFnOrApp` globals, without duplicating un-collapsed
`.recStar` wrappers (`*.casesOn` or `coreKnot`) across callers, and restricting work to live
globals reachable from `P.roots`. -/
private def produceSafeInlineRound (B : Anf.Inline.Budgets) (P : Anf.Program) (hoCap : Nat)
    (forceInlineCIds : Src.NatSet := .leaf) (singleUseCap : Nat := 2048)
    (includeSmall : Bool := true) :
    Anf.Inline.Round :=
  let live := liveGlobals P
  let recs := Anf.Inline.recursive P
  let counts := callSiteCounts P live
  let isWrapKey (k : Key.GKey) : Bool :=
    match k with | .byName .. | .wrapper .. => true | _ => false
  let hoInl : Src.NatMap Bool :=
    Src.NatMap.ofList (P.globalList.map fun (g, gd) =>
      let cnt := counts.getD g 0
      let fnCnt := (Anf.Pipeline.countFn gd.body).1
      let isWrap := isWrapKey gd.key || isDictBuilder gd
      let ok :=
        !Anf.Inline.isNoInlineKey B.noInline gd.key &&
        !recs.contains g &&
        !callsRecStar P gd &&
        !(cnt > 1 && fnCnt ≥ 4 && !isWrap && !gd.ps.isEmpty) &&
        (gd.ps.isEmpty ||
          isWrap ||
          (expHasLargeNat gd.body && gd.body.nodesLe 64 && !P.roots.contains g) ||
          ((gkeyCId? gd.key).any forceInlineCIds.contains && gd.body.nodesLe 4096 && !P.roots.contains g) ||
          (Anf.Inline.hasFnOrApp gd.body && gd.body.nodesLe hoCap &&
            (cnt ≤ 1 || fnCnt == 0 || gd.body.nodesLe 32)))
      (g, ok))
  let singleUseInl : Src.NatMap Bool :=
    Src.NatMap.ofList (P.globalList.map fun (g, gd) =>
      let ok :=
        !Anf.Inline.isNoInlineKey B.noInline gd.key &&
        !recs.contains g &&
        !callsRecStar P gd &&
        counts.getD g 0 == 1 &&
        Anf.Inline.hasFnOrApp gd.body &&
        gd.body.nodesLe singleUseCap &&
        !P.roots.contains g
      (g, ok))
  let smallInl : Src.NatMap Bool :=
    Src.NatMap.ofList (P.globalList.map fun (g, gd) =>
      let cnt := counts.getD g 0
      let fnCnt := (Anf.Pipeline.countFn gd.body).1
      let isWrap := isWrapKey gd.key
      let ok :=
        !Anf.Inline.isNoInlineKey B.noInline gd.key &&
        !recs.contains g &&
        !callsRecStar P gd &&
        !(cnt > 1 && fnCnt ≥ 4 && !isWrap && !gd.ps.isEmpty) &&
        gd.body.nodesLe B.size
      (g, ok))
  P.globalList.filterMap fun (f, gd) =>
    if !live.contains f then none
    else
      -- Keep large callers (`> 3072` nodes, e.g. `checkDecl`/`defeqStep`/`coreKnot`) focused on
      -- closure-eliminating callees rather than bloating them with large single-use or small helpers.
      let allowSmall := includeSmall && gd.body.nodesLe 3072
      let sites : Std.HashSet Anf.GlobalId := gd.body.sites.foldl (·.insert ·) {}
      let refs := (gd.body.refs.foldl (init := (({} : Std.HashSet Anf.GlobalId), ([] : List Anf.GlobalId)))
        fun (seen, acc) g => if seen.contains g then (seen, acc) else (seen.insert g, g :: acc)).2.reverse
      let cs := refs.filter fun g =>
        g != f && (match P.global? g with
          | some gd' =>
            (hoInl.getD g false || (allowSmall && (smallInl.getD g false || singleUseInl.getD g false))) &&
            (gd'.ps.isEmpty || sites.contains g)
          | none => false)
      if cs.isEmpty then none else some (f, cs.take Anf.Inline.maxCertCallees)

/-- Wrapper-and-CAF inline oracle: inlines `.byName`, `.wrapper` (such as collapsed `*.casesOn`
and `*._sparseCasesOn_1` tables) and 0-arg CAFs (`Except.instMonad`, `Except.instMonadExceptOf`,
`instBEq*`, etc.) into their parents BEFORE normal functions (`pureFns`, `annotateCore`,
`runCertifiedKernel`, `Role.isCompilerTrust*`) are inlined across callers, so 108-arm `Role`
tables collapse to 0 lambdas immediately and `pureFns`/`runCertifiedKernel` remain single
external callers of `coreKnot`/`checkDeclsPure` for phase-0 `P4` specialization. -/
private def produceWrapperAndCafInlineRound (B : Anf.Inline.Budgets) (P : Anf.Program) :
    Anf.Inline.Round :=
  let live := liveGlobals P
  let recs := Anf.Inline.recursive P
  let counts := callSiteCounts P live
  let wrapInl : Src.NatMap Bool :=
    Src.NatMap.ofList (P.globalList.map fun (g, gd) =>
      let ok :=
        !Anf.Inline.isNoInlineKey B.noInline gd.key &&
        !recs.contains g &&
        !callsRecStar P gd &&
        (gd.ps.isEmpty ||
          isDictBuilder gd ||
          (expHasLargeNat gd.body && gd.body.nodesLe 64 && !P.roots.contains g) ||
          (counts.getD g 0 == 1 && gd.body.nodesLe 32 && !P.roots.contains g) ||
          match gd.key with
          | .byName .. | .wrapper .. => true
          | _ => false)
      (g, ok))
  P.globalList.filterMap fun (f, gd) =>
    if !live.contains f then none
    else
      let sites : Std.HashSet Anf.GlobalId := gd.body.sites.foldl (·.insert ·) {}
      let refs := (gd.body.refs.foldl (init := (({} : Std.HashSet Anf.GlobalId), ([] : List Anf.GlobalId)))
        fun (seen, acc) g => if seen.contains g then (seen, acc) else (seen.insert g, g :: acc)).2.reverse
      let cs := refs.filter fun g =>
        g != f && wrapInl.getD g false && (match P.global? g with
          | some gd' => gd'.ps.isEmpty || sites.contains g
          | none => false)
      if cs.isEmpty then none else some (f, cs.take Anf.Inline.maxCertCallees)

/-- One-level `.recStar` inline oracle: expands raw self-recursive recursor globals
(`rec*:ByteList.rec`, `rec*:WExpr.rec`, `rec*:Expr.rec`, etc.) one level into live
non-`recStar` callers (`f != g`). Because `Walk` clears `C.inline := []` inside the
inlined body, each `casesOn` call expands exactly once and the following `Shrink`
step β-reduces every minor-premise lambda and dead-code-eliminates the unused
recursive `ih` thunks, collapsing recursive-inductive `match`es to flat `case`s.
Guards against expanding a large `.recStar` at multiple sites in the same caller
where the combined copy cost would exceed `Walk.maxCopy`. -/
private def produceRecStarInlineRound (B : Anf.Inline.Budgets) (P : Anf.Program)
    (tried : Std.HashSet (String × String)) (maxNodes : Nat) : Anf.Inline.Round :=
  let live := liveGlobals P
  P.globalList.filterMap fun (f, gd) =>
    if !live.contains f || isRecStarKey gd.key then none
    else
      let fTag := gkeyTag gd.key
      let siteCounts : Src.NatMap Nat :=
        gd.body.sites.foldl (fun m g => m.insert g (m.getD g 0 + 1)) .leaf
      let sites := (gd.body.sites.foldl (init := ((.leaf : Src.NatSet), ([] : List Anf.GlobalId)))
        fun (seen, acc) g =>
          if seen.contains g then (seen, acc) else (Src.NatSet.insert seen g, g :: acc)).2.reverse
      let cs := sites.filter fun g =>
        g != f && (match P.global? g with
          | some gd' =>
            let sz := gd'.body.nodesUpTo (maxNodes + 1)
            let cnt := siteCounts.getD g 1
            isRawRecStarKey gd'.key &&
            !Anf.Inline.isNoInlineKey B.noInline gd'.key &&
            sz ≤ maxNodes &&
            (cnt == 1 || cnt * sz ≤ 16384) &&
            !tried.contains (fTag, gkeyTag gd'.key)
          | none => false)
      let sorted := (cs.toArray.qsort fun a b =>
        ((P.global? a).map (·.body.nodesUpTo maxNodes)).getD 0 <
        ((P.global? b).map (·.body.nodesUpTo maxNodes)).getD 0).toList
      if sorted.isEmpty then none else some (f, sorted.take Anf.Inline.maxCertCallees)

private def recordTriedRecStars (P : Anf.Program) (r : Anf.Inline.Round)
    (tried : Std.HashSet (String × String)) : Std.HashSet (String × String) :=
  r.foldl (init := tried) fun acc (f, cs) =>
    match P.global? f with
    | none => acc
    | some gdf =>
      let fTag := gkeyTag gdf.key
      cs.foldl (init := acc) fun acc2 g =>
        match P.global? g with
        | some gdg =>
          if isRawRecStarKey gdg.key then acc2.insert (fTag, gkeyTag gdg.key) else acc2
        | none => acc2

private def mergeRounds (r1 r2 : Anf.Inline.Round) : Anf.Inline.Round := Id.run do
  let mut byCaller : Std.HashMap Anf.GlobalId (List Anf.GlobalId) := {}
  let mut order : Array Anf.GlobalId := #[]
  for (f, cs) in r1 ++ r2 do
    match byCaller[f]? with
    | none =>
      order := order.push f
      byCaller := byCaller.insert f (cs.take Anf.Inline.maxCertCallees)
    | some prev =>
      let merged := cs.foldl (init := prev) fun acc g =>
        if acc.contains g || acc.length ≥ Anf.Inline.maxCertCallees then acc else acc ++ [g]
      byCaller := byCaller.insert f merged
  return order.toList.filterMap fun f =>
    (byCaller[f]?).bind fun cs => if cs.isEmpty then none else some (f, cs)

/-- Closure/dictionary-consumer inline oracle: inlines non-recursive callees that receive a
known closure or closure-carrying constructor (e.g. `Monad`, `BEq`, `DecidableEq`, `ForIn`,
`CoreFns`) at a live call site, bounded by `maxNodes` (or `≤ 4096` for single-call-site callees). -/
private def produceClosureConsumerRound (B : Anf.Inline.Budgets) (P : Anf.Program)
    (maxNodes : Nat) : Anf.Inline.Round :=
  let live := liveGlobals P
  let recs := Anf.Inline.recursive P
  let counts := callSiteCounts P live
  P.globalList.filterMap fun (f, gd) =>
    if !live.contains f then none
    else
      let initDefs := blankDefs .leaf 0 gd.ps.length
      let calls := collectDictSpecExp P f initDefs gd.ps.length gd.body
      let cs := (calls.foldl (init := ((.leaf : Src.NatSet), ([] : List Anf.GlobalId)))
        fun (seen, acc) (g, _, _, _, _) =>
          if seen.contains g then (seen, acc) else (Src.NatSet.insert seen g, g :: acc)).2.reverse
      let cs := cs.filter fun g =>
        g != f && !recs.contains g && !P.roots.contains g &&
        (match P.global? g with
          | some gd' =>
            let cnt := counts.getD g 0
            let isWrap := match gd'.key with | .byName .. | .wrapper .. => true | _ => false
            !Anf.Inline.isNoInlineKey B.noInline gd'.key &&
            !callsRecStar P gd' &&
            !(cnt > 1 && (Anf.Pipeline.countFn gd'.body).1 ≥ 4 && !isWrap && !gd'.ps.isEmpty) &&
            (gd'.body.nodesLe maxNodes || (cnt == 1 && gd'.body.nodesLe 12288))
          | none => false)
      if cs.isEmpty then none else some (f, cs.take Anf.Inline.maxCertCallees)

/-- Known-constructor bounded unroll oracle: unrolls small recursive or `.recStar`-calling
closure combinators (e.g. `List.map`, `List.any`, `List.foldlM`, `rec*:List.rec`) one constructor
layer at a time when called with a known data constructor (`.con`, e.g. a literal list) at a
parameter scrutinized by `case` in the callee AND carrying a closure or partial application
(e.g. `Role.spec`'s `natNatEqns`, `checkBasisDecl`'s `kind.declsA.foldlM installBasisDecl`,
`compilerTrustKeys.any`). Guaranteed to reduce finite literal constructor depth by 1 per step
without unrolling unknown-input loops. -/
private def produceKnownConRecUnrollRound (B : Anf.Inline.Budgets) (P : Anf.Program)
    (maxNodes : Nat) : Anf.Inline.Round :=
  let live := liveGlobals P
  let recs := Anf.Inline.recursive P
  let scrutMasks : Src.NatMap (List Bool) :=
    Src.NatMap.ofList (P.globalList.filterMap fun (g, gd) =>
      if (recs.contains g || callsRecStar P gd) &&
          !Anf.Inline.isNoInlineKey B.noInline gd.key &&
          !P.roots.contains g &&
          gd.body.nodesLe maxNodes then
        let sm := paramScrutinizedMask gd
        if sm.any id then some (g, sm) else none
      else none)
  P.globalList.filterMap fun (f, gd) =>
    if !live.contains f then none
    else
      let initDefs := blankDefs .leaf 0 gd.ps.length
      let calls := collectDictSpecExp P f initDefs gd.ps.length gd.body
      let cs := (calls.foldl (init := ((.leaf : Src.NatSet), ([] : List Anf.GlobalId)))
        fun (seen, acc) (g, _, _, _, conMask) =>
          if g == f || seen.contains g then (seen, acc)
          else
            match scrutMasks.get? g with
            | some sm =>
              let hitsScrutCon :=
                sm.length == conMask.length &&
                (sm.zip conMask).any fun (s, c) => s && c
              if hitsScrutCon then (Src.NatSet.insert seen g, g :: acc)
              else (seen, acc)
            | none => (seen, acc)).2.reverse
      if cs.isEmpty then none else some (f, cs.take Anf.Inline.maxCertCallees)

private def shrinkCallerToFixed (P : Anf.Program) (p : Anf.Shrink.Params) (gd : Anf.GDef) :
    Option Anf.GDef := Id.run do
  let mut cur := gd
  for _ in [0:16] do
    match Anf.Shrink.round P p cur with
    | .error _ => return none
    | .ok (next, f) =>
      if !(next.body.nodesLe 14336 &&
          decide (next.body.depthUpTo Anf.maxDepth Anf.maxGlobalNodes ≤ Anf.maxDepth)) then
        return none
      if f.total == 0 then return some next
      cur := next
  return none

private def callerShrinksOk (P : Anf.Program) (p : Anf.Shrink.Params) (gd : Anf.GDef) : Bool :=
  (shrinkCallerToFixed P p gd).isSome

private def hoCapOk (hoGrowthCap : Nat) (gdOld gdNew : Anf.GDef) : Bool :=
  if hoGrowthCap == 0 then true
  else if !Anf.Inline.hasFnOrApp gdNew.body || gdNew.body.nodesLe hoGrowthCap then true
  else
    let fnOld := (Anf.Pipeline.countFn gdOld.body).1
    let fnNew := (Anf.Pipeline.countFn gdNew.body).1
    decide (fnNew < fnOld) ||
    decide (gdNew.body.nodesUpTo (Anf.maxGlobalNodes + 1) ≤ gdOld.body.nodesUpTo (Anf.maxGlobalNodes + 1))

/-- Find the largest subset of `cs` that can be inlined into `f` while staying within
`Walk.global` budgets, keeping `f` cleanly shrinkable by `Anf.Shrink.round`, and not growing
an unspecialized higher-order global past `hoGrowthCap` (`0` disables the cap) after shrinking. -/
private def filterCallerFitting (P : Anf.Program) (p : Anf.Shrink.Params)
    (f : Anf.GlobalId) (cs : List Anf.GlobalId) (hoGrowthCap : Nat := 0) :
    Option (Anf.GlobalId × List Anf.GlobalId) :=
  match P.global? f with
  | none => none
  | some gd =>
    let fits (sub : List Anf.GlobalId) : Bool :=
      match (Anf.Walk.global { prog := P, «inline» := sub } gd).run {} with
      | .error _ => false
      | .ok (gd', _) =>
        if gd'.body.nodesLe Anf.maxGlobalNodes &&
            decide (gd'.body.depthUpTo Anf.maxDepth Anf.maxGlobalNodes ≤ Anf.maxDepth) then
          match shrinkCallerToFixed P p gd' with
          | some gdShrunk => hoCapOk hoGrowthCap gd gdShrunk
          | none => false
        else false
    if fits cs then some (f, cs)
    else if cs.length ≤ 1 then none
    else
      let calleeRank (g : Anf.GlobalId) : Nat :=
        match P.global? g with
        | some gdg =>
          (if Anf.Inline.hasFnOrApp gdg.body then 0 else 100000) + gdg.body.nodesUpTo 8192
        | none => 200000
      let ordered := (cs.toArray.qsort fun a b => calleeRank a < calleeRank b).toList
      let okCs := ordered.filter fun c => fits [c]
      if okCs.isEmpty then none
      else if fits okCs then some (f, okCs)
      else
        let best := okCs.foldl (init := ([] : List Anf.GlobalId)) fun acc c =>
          let cand := acc ++ [c]
          if fits cand then cand else acc
        if best.isEmpty then none else some (f, best)

private def takeRoundSmart (B : Anf.Pipeline.Budgets) (P : Anf.Program) (r : Anf.Inline.Round)
    (backCap : Nat := Anf.maxBackWork) (hoGrowthCap : Nat := 0) :
    Option (Anf.Inline.Round × Anf.Program) :=
  if r.isEmpty || !Anf.Inline.checkCert r then none
  else
    let p := B.shrink.params
    let tryOne (sub : Anf.Inline.Round) : Option Anf.Program :=
      if sub.isEmpty || !Anf.Inline.checkCert sub then none
      else (Anf.Pipeline.Step.run p (.inline sub) P backCap).toOption
    let tryRaw (sub : Anf.Inline.Round) : Option (Anf.Program × Anf.Program) :=
      if sub.isEmpty || !Anf.Inline.checkCert sub || sub.length > P.size then none
      else match Anf.Inline.round P sub with
        | .ok (Q3, _) =>
          match Anf.Pipeline.checkReachable Q3 backCap with
          | .ok P3 => some (Q3, P3)
          | .error _ => none
        | .error _ => none
    let finishFit (rFit : Anf.Inline.Round) : Option (Anf.Inline.Round × Anf.Program) :=
      if rFit.isEmpty then none
      else match tryOne rFit with
      | some P3 => some (rFit, P3)
      | none =>
        let callerSize (f : Anf.GlobalId) : Nat :=
          ((P.global? f).map (·.body.nodesUpTo 4096)).getD 0
        let sorted := (rFit.toArray.qsort fun a b => callerSize a.1 < callerSize b.1).toList
        binarySearchPrefix sorted tryOne
    match tryRaw r with
    | some (Q3, P3) =>
      -- Check `hoCapOk` and `callerShrinksOk` on the un-pruned `Q3` (where every global ID `f`
      -- matches `P`, before `checkReachable`'s `Prune.run` renumbers globals).
      let bad : Std.HashSet Anf.GlobalId :=
        r.foldl (init := {}) fun acc (f, _) =>
          match P.global? f, Q3.global? f with
          | some gdOld, some gd' =>
            match shrinkCallerToFixed Q3 p gd' with
            | some gdShrunk => if hoCapOk hoGrowthCap gdOld gdShrunk then acc else acc.insert f
            | none => acc.insert f
          | _, some gd' => if callerShrinksOk Q3 p gd' then acc else acc.insert f
          | _, none => acc
      if bad.isEmpty then some (r, P3)
      else
        let rFit := r.filterMap fun (f, cs) =>
          if bad.contains f then filterCallerFitting P p f cs hoGrowthCap else some (f, cs)
        finishFit rFit
    | none =>
      let rFit := r.filterMap fun (f, cs) => filterCallerFitting P p f cs hoGrowthCap
      finishFit rFit

private def produceDictSpecCert (B : Anf.Specialize.Budgets) (inv : Nat) (P : Anf.Program) :
    Anf.Specialize.Cert := Id.run do
  let live := liveGlobals P
  let recs := Anf.Inline.recursive P
  let extCallers := extCallerCounts P live
  let selfMasks : Src.NatMap (List Bool) :=
    Src.NatMap.ofList (P.globalList.map fun (g, gd) => (g, Anf.Specialize.fixedMask g gd))
  let hoMap : Src.NatMap Bool :=
    Src.NatMap.ofList (P.globalList.map fun (g, gd) => (g, Anf.Inline.hasFnOrApp gd.body))
  let fnCntMap : Src.NatMap Nat :=
    Src.NatMap.ofList (P.globalList.map fun (g, gd) => (g, (Anf.Pipeline.countFn gd.body).1))
  let sizeMap : Src.NatMap Nat :=
    Src.NatMap.ofList (P.globalList.map fun (g, gd) => (g, gd.body.nodesUpTo 4096))
  let mut byPair : Std.HashMap (Anf.GlobalId × Anf.GlobalId) (Nat × List Bool) := {}
  for (f, gd) in P.globalList do
    if !live.contains f then continue
    let initDefs := blankDefs .leaf 0 gd.ps.length
    let calls := collectDictSpecExp P f initDefs gd.ps.length gd.body
    for (g, closureMask, strictSharedMask, dictMask, _) in calls do
      if let some gdg := P.global? g then
        if closureMask.length == gdg.ps.length && closureMask.length ≤ Anf.Specialize.maxCertMask then
          let applySelf (m : List Bool) : List Bool :=
            match selfMasks.get? g with
            | some fm@(_ :: _) =>
              if fm.length == m.length then
                (m.zip fm).map fun (a, b) => a && b
              else []
            | _ => m
          let sz := sizeMap.getD g 0
          -- Recursive callees: single-caller and tiny combinators (`sz ≤ 128`, e.g. `List.foldlM`)
          -- specialize on all closure args; large multi-caller loops (`coreKnot`, `defeqLoop`,
          -- `whnfLoop`) restrict to `strictSharedFixed` (no local `.fn`s) to prevent cloning.
          -- Non-recursive callees ONLY specialize on dictionary/global/pap args (`dictFixed`,
          -- e.g. `Except.instMonad` / `fueledOps`), never bare anonymous `.fn` minor premises of
          -- `*.match_1` / `match_on_same_ctor` splitters (which P3 inlines directly).
          let strictSharedFixed := applySelf strictSharedMask
          let dictFixed := applySelf dictMask
          let mask :=
            if recs.contains g then
              if extCallers.getD g 0 ≤ 1 || sz ≤ 128 then applySelf closureMask
              else if strictSharedFixed.any id then strictSharedFixed
              else if sz ≤ 512 then applySelf closureMask
              else []
            else if dictFixed.any id then dictFixed
            else []
          if mask.any id && Anf.Specialize.fixedOk gdg g mask then
            -- Prioritize multi-dict recursive combinators (`List.foldlM` on `[Monad]` + callback)
            -- and monadic dict callees (`fnCnt ≥ 4` or `dictCount ≥ 2`, e.g. `checkDecl`/
            -- `checkNativeRec`/`checkIotaRules`/`checkIotaThmN`/`checkProjLookups`/`checkConstantVal`)
            -- strictly ahead of 1-arg `List.map`/`List.all`.
            let dictCount := dictFixed.countP id
            let fnCnt := fnCntMap.getD g 0
            let fnBonus := (200 - min fnCnt 200) * 1000
            let recPenalty :=
              if recs.contains g && dictCount ≥ 2 then 0
              else if !recs.contains g && (fnCnt ≥ 4 || dictCount ≥ 2) then 10000 + fnBonus
              else if recs.contains g then 300000 + fnBonus
              else if !P.roots.contains g && sz ≤ 1024 then 700000
              else 600000
            let cost :=
              (if hoMap.getD g false then 0 else 10000000) +
              recPenalty +
              (if mask.all id then 250000 else 0) +
              sz
            match byPair[(f, g)]? with
            | some (oldCost, oldMask) =>
              let merged := (oldMask.zip mask).map fun (a, b) => a || b
              if Anf.Specialize.fixedOk gdg g merged then
                byPair := byPair.insert (f, g) (min oldCost cost, merged)
            | none =>
              byPair := byPair.insert (f, g) (cost, mask)
  let ranked := byPair.toList.toArray.qsort fun a b =>
    a.2.1 < b.2.1 || (a.2.1 == b.2.1 && a.1.2 < b.1.2)
  let cap := min (max B.maxSpecs Anf.Specialize.maxCertDecisions) Anf.Specialize.maxCertDecisions
  let decisions : List Anf.Specialize.Decision :=
    (ranked.toList.take cap).map fun ((caller, callee), (_, mask)) => { caller, callee, mask }
  return { inv, decisions }

private def takeSpecStep (p : Anf.Shrink.Params) (P : Anf.Program) (sc : Anf.Specialize.Cert)
    (backCap : Nat := Anf.maxBackWork) :
    Option (Anf.Specialize.Cert × Anf.Program) :=
  if sc.decisions.isEmpty then none
  else
    let baseKeyTrie : Anf.Defun.KeyTrie :=
      P.globalList.foldl (init := .empty) fun t (g, gd) =>
        t.add (Anf.Defun.gkeyCode gd.key) (gd.key, g)
    -- Check `callerShrinksOk` and key-uniqueness on the un-pruned specialization output `S`
    -- (before `checkReachable`'s `Prune.run` renumbers global IDs!), where newly added `spec(...)`
    -- globals live at exact indices `P.size .. S.size - 1` and modified callers keep their `P` IDs.
    let touchedShrinkOk (ds : List Anf.Specialize.Decision) (S : Anf.Program) : Bool :=
      let newPairs : List (Key.GKey × Anf.GlobalId) :=
        (List.range (S.size - P.size)).filterMap fun k =>
          (S.global? (P.size + k)).map fun gd' => (gd'.key, P.size + k)
      if (Anf.Defun.firstEqualKeysT newPairs baseKeyTrie).isSome then false
      else
        let newOk := (List.range (S.size - P.size)).all fun k =>
          match S.global? (P.size + k) with
          | some gd' => callerShrinksOk S p gd'
          | none => true
        if !newOk then false
        else
          let callers := (ds.foldl (init := ((.leaf : Src.NatSet), ([] : List Anf.GlobalId)))
            fun (seen, acc) d =>
              if seen.contains d.caller then (seen, acc) else (Src.NatSet.insert seen d.caller, d.caller :: acc)).2
          callers.all fun f =>
            match P.global? f, S.global? f with
            | some gdOld, some gdNew =>
              if callerShrinksOk P p gdOld then callerShrinksOk S p gdNew else true
            | _, some gdNew => callerShrinksOk S p gdNew
            | _, none => true
    let runOne (ds : List Anf.Specialize.Decision) : Option (Anf.Specialize.Cert × Anf.Program) :=
      if ds.isEmpty then none
      else
        let c : Anf.Specialize.Cert := { sc with decisions := ds }
        match Anf.Specialize.run c P with
        | .ok S =>
          if S.size == P.size || !touchedShrinkOk ds S then none
          else match Anf.Pipeline.checkReachable S backCap with
            | .ok P4 => some (c, P4)
            | .error _ => none
        | .error _ => none
    match runOne sc.decisions with
    | some r => some r
    | none =>
      let good := sc.decisions.filter fun d => (runOne [d]).isSome
      match runOne good with
      | some r => some r
      | none =>
        match binarySearchPrefix good runOne with
        | some (_, r) => some r
        | none => none

/-- Trace the top-lambda unspecialized global (e.g. `checkDecl`) across `stages` and probe
its caller sites / `Anf.Specialize.run` verdict on the final `P` so we can see immediately
why it remained unspecialized (node size vs `Specialize.maxWork` vs `callerShrinksOk` vs no
known-closure call sites). -/
private def diagnoseSpecBlocker (input : Recheck.Input) (src : Src.Program)
    (stages : List (String × Anf.Program)) (P : Anf.Program) : String := Id.run do
  let addrToName : Std.HashMap Ixon.Address String :=
    match Src.AutoHints.extractNamedMap input.env with
    | .ok nmMap => nmMap.fold (init := {}) fun m nm a => m.insert a nm
    | .error _ => {}
  let topTarget? : Option (Anf.GlobalId × Anf.GDef) :=
    P.globalList.foldl (init := none) fun best (g, gd) =>
      let c := (Anf.Pipeline.countFn gd.body).1
      match best with
      | none => if c > 0 then some (g, gd) else none
      | some (_, gdB) => if c > (Anf.Pipeline.countFn gdB.body).1 then some (g, gd) else best
  let some (tg, tgd) := topTarget? | return ""
  let tLbl := gkeyLabel src addrToName tgd.key
  let mut hist : Array String := #[]
  let mut idx := 0
  for (stName, Q) in stages do
    if idx < 10 || stName == "P4" then
      let matchG := Q.globalList.find? fun (_, gd) => gkeyLabel src addrToName gd.key == tLbl
      if let some (qg, qgd) := matchG then
        let qn := qgd.body.nodesUpTo 20000
        let qf := (Anf.Pipeline.countFn qgd.body).1
        let qCallers := Q.globalList.filterMap fun (f, fgd) =>
          if f != qg && fgd.body.sites.contains qg then some (gkeyLabel src addrToName fgd.key) else none
        hist := hist.push s!"{idx}:{stName}(n={qn},fn={qf},cs={qCallers.take 2})"
    idx := idx + 1
  -- Probe callers of `tg` in final `P`
  let live := liveGlobals P
  let mut callerInfo : Array String := #[]
  for (f, fgd) in P.globalList do
    if !live.contains f || f == tg then continue
    let hasSite := fgd.body.sites.contains tg
    let hasRef := fgd.body.refs.contains tg
    if !hasSite && !hasRef then continue
    let calls := collectDictSpecExp P f (blankDefs .leaf 0 fgd.ps.length) fgd.ps.length fgd.body
    let hits := calls.filter fun (g, _, _, _, _) => g == tg
    let maskStr := match hits.head? with
      | some (_, cm, _, dm, _) =>
        let specVerdict := match Anf.Specialize.run { inv := 99, decisions := [{ caller := f, callee := tg, mask := cm }] } P with
          | .error e => s!"err:{e}"
          | .ok S =>
            if S.size == P.size then "noop"
            else
              let shOk := match S.global? P.size with
                | some ngd =>
                  let nn := ngd.body.nodesUpTo 20000
                  s!"newN={nn},shOk={callerShrinksOk S preShrinkParams ngd}"
                | none => "missing"
              s!"ok({shOk})"
        s!"cm={cm.map fun (b : Bool) => if b then 1 else 0},dm={dm.map fun (b : Bool) => if b then 1 else 0},spec={specVerdict}"
      | none => "noDictCall"
    callerInfo := callerInfo.push s!"{gkeyLabel src addrToName fgd.key}(site={hasSite},ref={hasRef},{maskStr})"
  return s!" [spec-probe {tLbl}: hist=[{", ".intercalate (hist.toList.take 14)}] callers=[{", ".intercalate (callerInfo.toList.take 4)}]]"

/-- Like `Anf.Shrink.fixpointWithin`, but stops before any round that would grow an
unspecialized higher-order (`hasFnOrApp`) global above `hoGrowthCap` nodes (`0` disables the
cap), keeping polymorphic monadic functions (`checkDecl`, `checkDefnVal`, `checkNativeRec`,
`checkIotaThmN`, `checkIotaThm`) compact until `P4` specializes them on concrete
`[Monad]`/`CheckerOps` instances (well below `√Specialize.maxWork = 8192`). -/
private def fixpointWithinHoCap (force : Option Bool) (P : Anf.Program) (p : Anf.Shrink.Params)
    (hoGrowthCap : Nat) (gd : Anf.GDef) :
    Nat → Nat → Nat → Anf.Walk.Fires → Anf.GDef × Nat × Nat × Anf.Walk.Fires
  | 0, n, work, acc => (gd, n, work, acc)
  | budget + 1, n, work, acc =>
    match Anf.Shrink.produceRound force P p gd with
    | .error _ => (gd, n, work, acc)
    | .ok (gd', f) =>
      if f.total == 0 then (gd, n, work, acc)
      else
        let capBlocked : Bool :=
          decide (hoGrowthCap > 0) &&
          Anf.Inline.hasFnOrApp gd'.body &&
          !gd'.body.nodesLe hoGrowthCap &&
          decide (gd'.body.nodesUpTo (Anf.maxGlobalNodes + 1) > gd.body.nodesUpTo (Anf.maxGlobalNodes + 1)) &&
          !decide ((Anf.Pipeline.countFn gd'.body).1 < (Anf.Pipeline.countFn gd.body).1)
        if !capBlocked &&
            gd'.body.nodesLe Anf.maxGlobalNodes &&
            decide (gd'.body.depthUpTo Anf.maxDepth Anf.maxGlobalNodes ≤ Anf.maxDepth) &&
            decide (work + f.work ≤ Anf.maxStepWork) then
          fixpointWithinHoCap force P p hoGrowthCap gd' budget (n + 1) (work + f.work) (acc.add f)
        else (gd, n, work, acc)

/-- Live-only `Anf.Shrink` certificate producer: assigns `0` shrink rounds to unreachable
globals (`!live.contains g`) so dead pre-specialization globals never consume `Anf.maxStepWork`
and starve live specialized globals at high global IDs. When `hoGrowthCap > 0`, higher-order
globals (including partially specialized `.spec` globals whose lambda count does not decrease)
stop shrinking before crossing `hoGrowthCap` while still `hasFnOrApp`.
Produces a standard `Anf.Shrink.Cert`. -/
private def produceLiveShrink (B : Anf.Shrink.Budgets) (P : Anf.Program)
    (hoGrowthCap : Nat := 0) :
    Anf.Shrink.Cert × Anf.Program × Anf.Walk.Fires :=
  let live := liveGlobals P
  -- Prioritize live higher-order / high-lambda globals (especially freshly specialized `.spec`
  -- globals appended at high `GlobalId`s) first when threading `Anf.maxStepWork`, so low-ID
  -- first-order globals never starve `spec(checkIotaThmN)` / `spec(installProjFnStep)` of rounds.
  -- `Anf.Shrink.runGlobals` runs every round against the unchanged pre-step `P`, so total work is
  -- additive and independent of global iteration order.
  let rankedLive :=
    (P.globalList.filter (fun (g, _) => live.contains g)).toArray.qsort fun (g1, gd1) (g2, gd2) =>
      let ho1 := Anf.Inline.hasFnOrApp gd1.body
      let ho2 := Anf.Inline.hasFnOrApp gd2.body
      if ho1 != ho2 then ho1
      else
        let fn1 := (Anf.Pipeline.countFn gd1.body).1
        let fn2 := (Anf.Pipeline.countFn gd2.body).1
        if fn1 != fn2 then fn1 > fn2
        else g1 > g2
  let (shrunkMap, roundMap, totalFires, _) :=
    rankedLive.foldl (init := ((.leaf : Src.NatMap Anf.GDef), (.leaf : Src.NatMap Nat), ({} : Anf.Walk.Fires), 0))
      fun (gm, rm, fires, work) (g, gd) =>
        let (gd', n, work', f) :=
          if hoGrowthCap == 0 then Anf.Shrink.fixpointWithin B.pendForce P B.params gd B.rounds 0 work {}
          else fixpointWithinHoCap B.pendForce P B.params hoGrowthCap gd B.rounds 0 work {}
        (gm.insert g gd', rm.insert g n, fires.add f, work')
  let globals' := Src.NatMap.ofList (P.globalList.map fun (g, gd) => (g, shrunkMap.getD g gd))
  let P' := { P with globals := globals' }
  let cert := (List.range P.size).map fun g => roundMap.getD g 0
  (cert, P', totalFires)

private def liveShrinkFixpoint (B : Anf.Pipeline.Budgets) (reserve : Nat) :
    Nat → Anf.Program → Array Anf.Pipeline.Step → Array (String × Anf.Program) →
      Anf.Walk.Fires → (cap : Nat := Anf.maxBackWork) → (hoGrowthCap : Nat := 0) →
      Anf.Program × Array Anf.Pipeline.Step × Array (String × Anf.Program) × Anf.Walk.Fires
  | 0, P, steps, stages, fires, _, _ => (P, steps, stages, fires)
  | fuel + 1, P, steps, stages, fires, cap, hoGrowthCap =>
    if steps.size + reserve > Anf.Pipeline.maxSteps then (P, steps, stages, fires)
    else
      let (c, P2, f) := produceLiveShrink B.shrink P hoGrowthCap
      if c.all (· == 0) then (P, steps, stages, fires)
      else
        match Anf.Pipeline.checkGlobalNodes P2 cap with
        | .error _ => (P, steps, stages, fires)
        | .ok P2 =>
          liveShrinkFixpoint B reserve fuel P2 (steps.push (.shrink c)) (stages.push ("P2", P2))
            (fires.add f) cap hoGrowthCap

private def diagnoseAnfBudget (stage : String) (P : Anf.Program) (backCap : Nat) : String :=
  let progNodes := Anf.Pipeline.programNodesUpTo P.globalList 0
  let maxG := P.globalList.foldl (init := 0) fun acc (_, gd) =>
    max acc (gd.body.nodesUpTo (Anf.maxGlobalNodes + 1))
  let maxD := P.globalList.foldl (init := 0) fun acc (_, gd) =>
    max acc (gd.body.depthUpTo (Anf.maxDepth + 1) Anf.maxGlobalNodes)
  let bw := Anf.backWork P
  s!" ({stage}: globals={P.size}, progNodes={progNodes}/{Anf.maxProgramNodes}, \
maxGlobalNodes={maxG}/{Anf.maxGlobalNodes}, maxDepth={maxD}/{Anf.maxDepth}, \
backWork={bw}/{backCap})"

private def takeLargeLitRound (p : Anf.Shrink.Params) (P : Anf.Program) (r : Anf.Inline.Round)
    (backCap : Nat := Anf.maxBackWork) : Option (Anf.Inline.Round × Anf.Program) :=
  if r.isEmpty || !Anf.Inline.checkCert r then none
  else
    let tryOne (sub : Anf.Inline.Round) : Option Anf.Program :=
      if sub.isEmpty || !Anf.Inline.checkCert sub then none
      else (Anf.Pipeline.Step.run p (.inline sub) P backCap).toOption
    match tryOne r with
    | some P3 => some (r, P3)
    | none =>
      let good := r.filter fun pair => (tryOne [pair]).isSome
      match tryOne good with
      | some P3 => some (good, P3)
      | none => binarySearchPrefix good tryOne

private def takePostLargeLitRound (p : Anf.Shrink.Params) (P : Anf.Program) (r : Anf.Inline.Round)
    (backCap : Nat := Anf.maxBackWork) : Option (Anf.Inline.Round × Anf.Program) :=
  if r.isEmpty || !Anf.Inline.checkCert r then none
  else
    let tryOne (sub : Anf.Inline.Round) : Option Anf.Program :=
      if sub.isEmpty || !Anf.Inline.checkCert sub then none
      else (Anf.Pipeline.PostStep.run p (.inline sub) P backCap).toOption
    match tryOne r with
    | some P3 => some (r, P3)
    | none =>
      let good := r.filter fun pair => (tryOne [pair]).isSome
      match tryOne good with
      | some P3 => some (good, P3)
      | none => binarySearchPrefix good tryOne

private def produceAnfDictSpec (B0 : Anf.Pipeline.Budgets) (L : Lam.Program)
    (backCap : Nat := Anf.maxBackWork)
    (forceInlineCIds : Src.NatSet := .leaf) :
    Except String Anf.Pipeline.Trace := do
  -- Keep pre-P8 case-of-case / small-join thresholds tight (`preShrinkParams`) so large `Expr`
  -- matches and `checkDecl` do not duplicate fallback arms or trip `Walk.maxCopy`; move-only
  -- `pendOk`, `beta`, `dead`, `joinOnce`, and closure-taking joins still fire at full strength,
  -- and post-P8 uses aggressive dispatcher shrinking independently via `PostCert.shrink`.
  let B : Anf.Pipeline.Budgets :=
    { B0 with shrink := { B0.shrink with params := preShrinkParams } }
  let postShrinkParams : Anf.Shrink.Params :=
    { caseOfCase := 256, smallJoin := Anf.Shrink.maxCertSmallJoin }
  let Bpost : Anf.Pipeline.Budgets :=
    { B0 with shrink := { B0.shrink with params := postShrinkParams } }
  let p0 ← Anf.Pipeline.checkLamNodes L >>= Anf.convert
  let p1 ← (Anf.Pipeline.checkGlobalNodes p0 backCap).mapError fun m =>
    m ++ diagnoseAnfBudget "P1" p0 backCap
  let mut P := p1
  let mut steps : Array Anf.Pipeline.Step := #[]
  let mut stages : Array (String × Anf.Program) := #[("P1", p1)]
  let mut fires : Anf.Walk.Fires := {}
  let (c, P2, f) := produceLiveShrink B.shrink P 5000
  P ← (Anf.Pipeline.checkGlobalNodes P2 backCap).mapError fun m =>
    m ++ diagnoseAnfBudget "P2" P2 backCap
  fires := fires.add f
  steps := steps.push (.shrink c); stages := stages.push ("P2", P)
  P := Anf.Prune.run P
  steps := steps.push .prune; stages := stages.push ("prune", P)
  let applyShrink (reserve maxRounds : Nat) (P0 : Anf.Program) (steps0 : Array Anf.Pipeline.Step)
      (stages0 : Array (String × Anf.Program)) (fires0 : Anf.Walk.Fires) :
      Anf.Program × Array Anf.Pipeline.Step × Array (String × Anf.Program) × Anf.Walk.Fires :=
    liveShrinkFixpoint B reserve maxRounds P0 steps0 stages0 fires0 backCap 5000
  let mut triedRecStars : Std.HashSet (String × String) := {}
  -- Collapse `.recStar` recursors into their `*.casesOn` / `_sparseCasesOn` wrappers FIRST
  -- (before `produceSafeInlineRound` duplicates those wrappers across callers!) so every
  -- `Expr.casesOn` / `Role.rec` / `Level.casesOn` shrinks to 0 lambdas in 1 step.
  if !liveFirstOrder P (liveGlobals P) && steps.size + 5 ≤ Anf.Pipeline.maxSteps then
    let rr := produceRecStarInlineRound B.inline P triedRecStars 8192
    if let some (r', P3) := takeRoundSmart B P rr backCap then
      triedRecStars := recordTriedRecStars P r' triedRecStars
      steps := steps.push (.inline r'); stages := stages.push ("P3", P3)
      (P, steps, stages, fires) := applyShrink 4 1 P3 steps stages fires
  -- Inline `.byName` / `.wrapper` tables (such as collapsed `Role._sparseCasesOn_1` and
  -- `Expr.casesOn`) and 0-arg CAFs (`Except.instMonad`, `Except.instMonadExceptOf`, `instBEq*`)
  -- into their parents BEFORE normal functions (`pureFns`, `annotateCore`, `runCertifiedKernel`,
  -- `Role.isCompilerTrust*`) inline across callers.
  for _ in [0:2] do
    if liveFirstOrder P (liveGlobals P) || steps.size + 5 > Anf.Pipeline.maxSteps then break
    let rw := produceWrapperAndCafInlineRound B.inline P
    let some (r', P3) := takeRoundSmart B P rw backCap | break
    steps := steps.push (.inline r'); stages := stages.push ("P3", P3)
    (P, steps, stages, fires) := applyShrink 4 1 P3 steps stages fires
  -- Up to 20 pipelined cascade phases (`P4 → P3 → P2`, 3 steps/phase instead of 4 inside
  -- `maxSteps = 64`, giving ~18 full P4+P3 phases + guaranteed uncapped final shrink & prune):
  -- P4 specializes depth-k callees using dicts exposed by phase (k-1)'s P2, P3 inlines
  -- `Except.bind`/`throwThe`/`*.match_*` into depth-(k-1) globals, and ONE P2 shrinks both.
  for phase in [0:20] do
    if liveFirstOrder P (liveGlobals P) || steps.size + 7 > Anf.Pipeline.maxSteps then break
    let mut madeProgress := false
    let sc := produceDictSpecCert B.spec phase P
    if let some (sc', P4) := takeSpecStep B.shrink.params P sc backCap then
      P := P4
      steps := steps.push (.specialize sc'); stages := stages.push ("P4", P)
      madeProgress := true
    if !liveFirstOrder P (liveGlobals P) && steps.size + 5 ≤ Anf.Pipeline.maxSteps then
      let rr := produceRecStarInlineRound B.inline P triedRecStars 8192
      let ru := produceKnownConRecUnrollRound B.inline P 512
      let rc := produceClosureConsumerRound B.inline P 1024
      let rs := produceSafeInlineRound B.inline P 512 forceInlineCIds 2048
      let rAll := mergeRounds rr (mergeRounds ru (mergeRounds rc rs))
      if let some (r', P3) := takeRoundSmart B P rAll backCap 5000 then
        triedRecStars := recordTriedRecStars P r' triedRecStars
        P := P3
        steps := steps.push (.inline r'); stages := stages.push ("P3", P)
        madeProgress := true
    if madeProgress then
      (P, steps, stages, fires) := applyShrink 4 1 P steps stages fires
    else
      if steps.size + 6 ≤ Anf.Pipeline.maxSteps then
        let rw := produceSafeInlineRound B.inline P 1024 forceInlineCIds
        let fallback :=
          (takeRoundSmart B P rw backCap).orElse fun _ =>
            takeRoundSmart B P (Anf.Inline.produceClosureRound B.inline P) backCap
        if let some (r', P3) := fallback then
          steps := steps.push (.inline r'); stages := stages.push ("P3", P3)
          (P, steps, stages, fires) := applyShrink 5 1 P3 steps stages fires
        else
          break
      else
        break
  if steps.size + 4 ≤ Anf.Pipeline.maxSteps then
    (P, steps, stages, fires) := liveShrinkFixpoint B 4 2 P steps stages fires backCap
  if steps.size + 3 ≤ Anf.Pipeline.maxSteps then
    let rl := produceLargeLitInlineRound B.inline P
    if !rl.isEmpty then
      if let some (r', P3) := takeLargeLitRound B.shrink.params P rl backCap then
        P := P3
        steps := steps.push (.inline r'); stages := stages.push ("P3", P)
  if steps.size + 2 ≤ Anf.Pipeline.maxSteps then
    (P, steps, stages, fires) := liveShrinkFixpoint B 2 4 P steps stages fires backCap
  if steps.size + 1 ≤ Anf.Pipeline.maxSteps then
    P := Anf.Prune.run P
    steps := steps.push .prune; stages := stages.push ("prune", P)
  let (post, postOut) : Option Anf.Pipeline.PostCert × Option Anf.Program :=
    if Anf.firstOrder P then (none, none)
    else match Anf.defun P backCap with
      | .ok Q8 =>
        let (pc0, Qout0) := Anf.Pipeline.producePostBy Bpost.shrink.params
          (fun Q => match Anf.Shrink.produce Bpost.shrink Q with
            | .ok (c, Q', _) => .ok (c, Q')
            | .error e => .error e)
          P.size Q8 B.inline.noInline backCap
        let (pc, Qout) :=
          if pc0.steps.length + 3 ≤ Anf.Pipeline.maxPostSteps then
            let rl := produceLargeLitInlineRound B.inline Qout0
            match takePostLargeLitRound Bpost.shrink.params Qout0 rl backCap with
            | none => (pc0, Qout0)
            | some (r', Q1) =>
              let (steps1, Q2) : List Anf.Pipeline.PostStep × Anf.Program :=
                match Anf.Shrink.produce Bpost.shrink Q1 with
                | .ok (c, _, _) =>
                  if c.any (· > 0) && c.length ≤ Q1.size && Anf.Shrink.checkCert c then
                    match Anf.Pipeline.PostStep.run Bpost.shrink.params (.shrink c) Q1 backCap with
                    | .ok Qs' => ([.inline r', .shrink c], Qs')
                    | .error _ => ([.inline r'], Q1)
                  else ([.inline r'], Q1)
                | .error _ => ([.inline r'], Q1)
              let Q3 := Anf.Prune.run Q2
              let extra : List Anf.Pipeline.PostStep :=
                if Q3.size < Q2.size then steps1 ++ [.prune] else steps1
              let pc1 : Anf.Pipeline.PostCert := { pc0 with steps := pc0.steps ++ extra }
              if Anf.Pipeline.checkPostCert pc1 then
                (pc1, if Q3.size < Q2.size then Q3 else Q2)
              else (pc0, Qout0)
          else (pc0, Qout0)
        (some pc, some Qout)
      | .error _ => (none, none)
  return { cert := { shrink := B.shrink.params, steps := steps.toList, post }
           stages := stages.toList, fires, postOut }

/-- Produce a `Recheck.Cert` up to Fir: tries standard `Recheck.produceAnf` first,
falling back to `produceAnfDictSpec` when `Anf.defun` or `Anf.maxBackWork` rejects an
unspecialized or large program, and annotating `relevance-S1` / admit / ANF failures
with diagnostics. Runs `produceSource` and `Lam.erase` only once. -/
private def produceFirAdaptive (cfg : Recheck.Config) (input : Recheck.Input)
    (inlineAddrs : List Ixon.Address := []) :
    Except Recheck.Err Recheck.Cert :=
  match Recheck.produceSource cfg input with
  | .error e =>
    if e.code == "relevance-S1" then
      .error { e with message := e.message ++ diagnoseRelevanceS1 cfg input }
    else if e.stage == .admit then
      .error { e with message := e.message ++ diagnoseAdmit cfg input }
    else
      .error e
  | .ok ⟨table, _, _, ann, src, checked, _⟩ =>
    match (Lam.erase src checked).mapError Recheck.Err.ofErase with
    | .error e => .error e
    | .ok (lam, _) =>
      let forceInlineCIds : Src.NatSet :=
        inlineAddrs.foldl (init := .leaf) fun s a =>
          match src.lookup a with
          | some cid => Src.NatSet.insert s cid
          | none => s
      let stdRes : Except Recheck.Err (Recheck.Cert × Fir.Program × Bool) := do
        let trace ← Recheck.produceAnf cfg.budgets lam
        let stdPre : Anf.Program := ((trace.stages.getLast?).map Prod.snd).getD default
        let (anf, _) ← Recheck.produceClosures src trace cfg.maxBackWork
        let fir ← (Fir.lower anf).mapError Recheck.Err.ofFir
        pure ({ table := Src.Table.TableCert.ofTable table, relevance := ann, mid := trace.cert }, fir,
          Anf.firstOrder stdPre)
      let runDictSpec (_ : Unit) : Except Recheck.Err (Recheck.Cert × Fir.Program × Bool) := do
        let trace ← (produceAnfDictSpec cfg.budgets lam cfg.maxBackWork forceInlineCIds).mapError fun m =>
          ({ stage := .anf, code := "anf.produce", message := m } : Recheck.Err)
        let pre : Anf.Program := ((trace.stages.getLast?).map Prod.snd).getD default
        let (anf, _) ← (Recheck.produceClosures src trace cfg.maxBackWork).mapError fun (eClos : Recheck.Err) =>
          { eClos with message := eClos.message ++
              diagnoseAnfFailure input src trace.cert.steps pre trace.postOut cfg.maxBackWork ++
              diagnoseSpecBlocker input src trace.stages pre }
        let fir ← (Fir.lower anf).mapError fun eFir =>
          let e' := Recheck.Err.ofFir eFir
          { e' with message := e'.message ++ diagnoseAnfFailure input src trace.cert.steps anf none cfg.maxBackWork }
        pure ({ table := Src.Table.TableCert.ofTable table, relevance := ann, mid := trace.cert }, fir,
          Anf.firstOrder pre)
      match stdRes with
      | .ok (stdCert, stdFir, stdFo) =>
        -- If standard `produceAnf` already reached first-order (`Anf.firstOrder stdPre`), use it
        -- directly; if it relied on P8 defunctionalization (`!stdFo`), run `produceAnfDictSpec`
        -- and prefer it whenever it reaches first-order or produces fewer FIR functions.
        if stdFo then
          .ok stdCert
        else
          match runDictSpec () with
          | .ok (dictCert, dictFir, dictFo) =>
            if dictFo || dictFir.size < stdFir.size then
              .ok dictCert
            else
              .ok stdCert
          | .error _ => .ok stdCert
      | .error e =>
        if e.stage != .anf then
          .error e
        else
          match runDictSpec () with
          | .ok (dictCert, _, _) => .ok dictCert
          | .error e2 =>
            .error { e2 with message := s!"{e2.message} (standard producer failed with: {e.message})" }

/-- Preserve the original source closure and kernel reading while changing the recheck's table proposals. -/
private def withFragmentHints (opts : FrontOptions) (input : Recheck.Input) : Recheck.Input :=
  if opts.bigNatProofFragment then
    {input with hints := {input.hints with proposals := filterCertifiedProposals input.program.known.pins input.hints.proposals}}
  else input

/-- Run `produceFir`, canonical relevance check, and `Recheck.runFir` on an ingested
input, retrying without `retryInline` on failure when `retryInline` is enabled. -/
def frontOfInput (input : Recheck.Input)
    (noInlineAddrs : List Ixon.Address := [])
    (opts : FrontOptions := {}) : Except String Front := do
  let input := withFragmentHints opts input
  let baseCfg := applyFrontOptions (Recheck.Config.forInput {} input) input.program noInlineAddrs opts
  let attempt (cfg : Recheck.Config) : Except Recheck.Err Front := do
    let cert ← produceFirAdaptive cfg input opts.inlineAddrs
    unless Recheck.checkCanonicalRelevance cfg input cert.table cert.relevance do
      throw { stage := .relevance, code := "relevance-canonical"
              message := "certificate relevance annotation does not match canonical annotator output" }
    let levels ← Recheck.runFir cfg input.program cert
    return { input, cfg, cert, levels }
  (Compile.withRetry baseCfg attempt).mapError (·.render)

/-- Ingress with an explicit `ixcc/k1-equations/1` or `ix/compile-equations/2` JSON sidecar,
`produceFir`, and `runFir`. -/
def front (bytes : ByteArray) (equations : Lean.Json) (roots : List String)
    (noInlineAddrs : List Ixon.Address := [])
    (limits : Ix.Kernel.Admission.Limits := admissionLimitsFor defaultMaxIxeBytes)
    (opts : FrontOptions := {}) : Except String Front := do
  let env ← (Ixon.V3.decodeAnonymousEnv bytes opts.maxIxeBytes opts.maxIxeEntries opts.maxObjectBytes).mapError fun m =>
    s!"ingress: decode: {m}"
  let sidecar ← parseHintsForEnv env equations
  let chosen : Array (Ixon.Address × Option String) ←
    if !sidecar.roots.isEmpty then
      if roots.isEmpty then pure sidecar.roots
      else
        match Recheck.selectRoots sidecar.roots roots with
        | .ok sel => pure sel
        | .error _ =>
          (Src.AutoHints.resolveRoots env roots).mapError fun m => s!"cli: cli.root: {m}"
    else
      (Src.AutoHints.resolveRoots env roots).mapError fun m => s!"cli: cli.root: {m}"
  if chosen.isEmpty then
    throw "ingress: roots: the sidecar names no root"
  let acc ← (Src.KernelFront.accept env limits).mapError fun r =>
    s!"ingress: kernel: {r.report}"
  let () ← (Src.KernelFront.defaultModeCheck acc).mapError fun r =>
    s!"ingress: mode-check: {r.report}"
  let pins := Src.KernelFront.pinsOfTable acc.table
  let proposals := appendInlineProposals sidecar.proposals opts.inlineAddrs
  let hints : Src.Hints := { roots := chosen, proposals }
  let records ← (Src.Ingress.reach env (Src.Ingress.Seeds.of hints pins) opts.maxObjectBytes opts.maxSharing).mapError fun m =>
    s!"ingress: decode: {m}"
  let p ← (Src.Ingress.readConsts env records (chosen.map (·.1))).mapError fun m =>
    s!"ingress: ingress: {m}"
  let p := { p with known := { pins } }
  let p := { p with known := Src.Pinned.known p }
  let rd ← (Src.KernelFront.Reading.build acc p).mapError fun m =>
    s!"ingress: faithful: {m}"
  let names := chosen.toList.zipIdx.map fun ((_, n), i) => n.getD s!"root{i}"
  let input : Recheck.Input :=
    { env, hints, program := p, names, kernel := { acc, rd, fe := Ix.Kernel.mkFEnv acc.env } }
  frontOfInput input noInlineAddrs opts

/-- Auto-discovered ingress (`Src.AutoHints.resolveRoots` + `Compile.ingressRoots`),
`produceFir`, and `runFir`, requiring no external `EQUATIONS.json` sidecar. -/
def frontAuto (bytes : ByteArray) (roots : List String := [])
    (limits : Ix.Kernel.Admission.Limits := admissionLimitsFor defaultMaxIxeBytes)
    (noInlineAddrs : List Ixon.Address := [])
    (opts : FrontOptions := {}) : Except String Front := do
  let env ← (Ixon.V3.decodeAnonymousEnv bytes opts.maxIxeBytes opts.maxIxeEntries opts.maxObjectBytes).mapError fun m =>
    s!"ingress: decode: {m}"
  let chosen ← (Src.AutoHints.resolveRoots env roots).mapError fun m => s!"cli: cli.root: {m}"
  let acc ← (Src.KernelFront.accept env limits).mapError fun r =>
    s!"ingress: kernel: {r.report}"
  let () ← (Src.KernelFront.defaultModeCheck acc).mapError fun r =>
    s!"ingress: mode-check: {r.report}"
  let pins := Src.KernelFront.pinsOfTable acc.table
  let names := chosen.toList.zipIdx.map fun ((_, n), i) => n.getD s!"root{i}"
  let namedRoots := chosen.zipIdx.map fun ((a, n), i) => (a, some (n.getD s!"root{i}"))
  let baseProposals := Src.AutoHints.discover env pins
  let proposals :=
    if opts.inlineAddrs.isEmpty then baseProposals
    else appendInlineProposals baseProposals opts.inlineAddrs
  let hints : Src.Hints := { roots := namedRoots, proposals }
  let records ← (Src.Ingress.reach env (Src.Ingress.Seeds.of hints pins) opts.maxObjectBytes opts.maxSharing).mapError fun m =>
    s!"ingress: decode: {m}"
  let p ← (Src.Ingress.readConsts env records (namedRoots.map (·.1))).mapError fun m =>
    s!"ingress: ingress: {m}"
  let p := { p with known := { pins } }
  let p := { p with known := Src.Pinned.known p }
  let rd ← (Src.KernelFront.Reading.build acc p).mapError fun m =>
    s!"ingress: faithful: {m}"
  let input : Recheck.Input :=
    { env, hints, program := p, names, kernel := { acc, rd, fe := Ix.Kernel.mkFEnv acc.env } }
  frontOfInput input noInlineAddrs opts

/-- A lowered program, linked with the `UInt64` library and prepared for the
one entry `Prog::main<i>`. -/
structure Linked where
  lowered : Aiur.Generic.Program Nat
  program : Aiur.Modules.Program F
  entry : String
  prepared : Aiur.Modules.Prepared program

/-- Lower a Fir program, link it and prepare it with export `i` as its entry. -/
def link (P : Fir.Program) (i : Nat) : Except String Linked := do
  let lowered ← lowerProgram P
  let m : Aiur.Modules.Program Nat :=
    { modules := [{ name := moduleName, body := .definitions { program := lowered } }] }
  let program := linkedProgram F m
  let entry := qualified (entryName i)
  let prepared ← Aiur.Modules.prepare program [entry]
  return { lowered, program, entry, prepared }

/-! ## The world check -/

/-- `World.checkWorld`'s three verdicts on the prepared source, and the
lowered functions that differ from it. -/
structure WorldReport where
  tables : Bool
  library : Bool
  functions : Bool
  failing : List String
  /-- The check refuses what it should: the lowered program with every body
  replaced by `()`, and a table against the empty row list. -/
  refuses : Bool

/-- `World.checkWorld` holds (and the check refused its two controls). -/
def WorldReport.ok (r : WorldReport) : Bool :=
  r.tables && r.library && r.functions && r.refuses

/-- Evaluate the world check on what `Aiur.Modules.prepare` returned. -/
def worldReport (l : Linked) : WorldReport :=
  let s := l.prepared.environment.source
  let changed : Aiur.Generic.Program Nat :=
    { l.lowered with functions := l.lowered.functions.map fun g => { g with body := .tuple [] } }
  { tables := World.checkTables s
    library := checkU64Functions s
    functions := World.checkFunctions s l.lowered
    failing := World.failing s l.lowered
    refuses := !World.checkFunctions s changed && !World.checkTable s "UInt8::pair_units" [] }

/-! ## The shape decision -/

/-- The source-progress lane's shape decision for root 0 at `n` `Nat`
arguments (`Progress.checkShape`), on the certificate its untrusted producer
proposes for the checked source. Where it holds, an accepted claim of the
entry is the source's value without the stuck-source disjunct
(`Progress.accepted_nat`); where it does not, the statement keeps the
disjunct. It does not gate the package. -/
def shapeCheck (f : Recheck.FrontFir) (n : Nat) : Bool :=
  match f.src.roots[0]? with
  | some (_, c) => Progress.checkShape f.src (SrcShape.Produce.produce f.src c) 0 n
  | none => false

/-! ## The two evaluators -/

/-- Read a `KernelPrim` multi-limb `Nat` (`Lists::List<UInt64::U64>`) back from `heap`. -/
def readbackLimbsP {p : Nat} [Fact (Nat.Prime p)] (heap : Aiur.Heap (ZMod p)) :
    Nat → Aiur.SourceValue (ZMod p) → Option Nat
  | 0, _ => none
  | fuel + 1, .ptr _ a =>
    match heap[a]? with
    | some (.construct _ "Nil" []) => some 0
    | some (.construct _ "Cons" [.tuple [.field b0, .field b1, .field b2, .field b3,
                                         .field b4, .field b5, .field b6, .field b7], tail]) => do
      let hi ← readbackLimbsP heap fuel tail
      let lo := Aiur.Library.U64.pack b0.val b1.val b2.val b3.val b4.val b5.val b6.val b7.val
      return lo + 2 ^ 64 * hi
    | _ => none
  | _ + 1, _ => none

/-- Read an `Obj` back through the heap as an observation over any prime field `ZMod p`:
`N` is a `Nat`, `BN` is a multi-limb `BigNat`, a source constructor its identity with its
loaded fields; an erased value, a string and a closure have none here. -/
def readbackP {p : Nat} [Fact (Nat.Prime p)] (P : Fir.Program) (heap : Aiur.Heap (ZMod p)) :
    Nat → Aiur.SourceValue (ZMod p) → Option Sem.Obs
  | 0, _ => none
  | _ + 1, .construct _ "N" [.field x] => some (.nat x.val)
  | fuel + 1, .construct _ "BN" [pLimbs] => (readbackLimbsP heap fuel pLimbs).map .nat
  | fuel + 1, .construct _ name ps => do
    let idx ← (objCtorNames P).idxOf? name
    let entry ← P.ctors[idx]?
    let .src cid := entry.key | none
    let fs ← ps.mapM fun q => match q with
      | .ptr _ a => heap[a]? >>= readbackP P heap fuel
      | _ => none
    return .ctor cid fs
  | _ + 1, _ => none

/-- Read an `Obj` back through the heap as an observation (Goldilocks specialization). -/
def readback (P : Fir.Program) (heap : Aiur.Heap F) : Nat → Aiur.SourceValue F → Option Sem.Obs :=
  readbackP P heap

/-- The Aiur evaluator's outcome for the linked entry on `Nat` inputs: an
observation, or why it found no derivation. -/
def aiurRun (P : Fir.Program) (l : Linked) (args : List Nat) (fuel : Nat := 100000000) :
    Except String (Aiur.SourceValue F × Option Sem.Obs) := do
  let hints := l.prepared.environment.source.checkedHints
    (Hints.dispatcher (fun (x : F) => x.val))
  let (value, heap) ← l.prepared.run l.entry (args.map fun n => .field (n : F)) fuel hints
  return (value, readback P heap 100000 value)

/-- Fir's outcome for export `i` at a large clock, as an observation. -/
def firRun (P : Fir.Program) (i : Nat) (args : List Nat) (clock : Nat := 1000000) :
    Sem.Result (Option Sem.Obs) :=
  (Fir.firRun P (i, args) clock).map Fir.obsV

/-! ## Circuits, packages, and BLAKE3 pins -/

/-- Per-chip summary `(name, columns, call lookups, memory lookups)` from an
optimized circuit artifact (before grouping and the depth pass). -/
def chipSummaryOfP {FieldTy : Type} [Field FieldTy] [DecidableEq FieldTy]
    {moduleProg : Aiur.Modules.Program FieldTy}
    {prepared : Aiur.Modules.Prepared moduleProg}
    (compiled : Aiur.Optimized.ModulesArtifact prepared) :
    List (String × Nat × Nat × Nat) :=
  compiled.circuit.artifact.system.chips.map fun c =>
    (c.name, c.numVars, c.sends.length, c.memory.length)

/-- Per-chip summary `(name, columns, call lookups, memory lookups)` from an
optimized Goldilocks circuit artifact (before grouping and the depth pass). -/
def chipSummaryOf {moduleProg : Aiur.Modules.Program F}
    {prepared : Aiur.Modules.Prepared moduleProg}
    (compiled : Aiur.Optimized.ModulesArtifact prepared) :
    List (String × Nat × Nat × Nat) :=
  chipSummaryOfP compiled

/-- Result of a single compilation + trace export: carries chip stats, the
serialized `.ixa` artifact (`IXAIURP\0` program package or `IXAIURX\0` execution
package), its pure-Lean BLAKE3 digest, the program-only package (`none` trace)
and digest for `PACKAGE.ixa.pin.json`, the artifact format version, and the
effective optimizer `maxDegree`. -/
structure Compiled where
  chips : List (String × Nat × Nat × Nat)
  kind : CompiledCert.ArtifactKind
  bytes : ByteArray
  digest : Ixon.Address
  programBytes : ByteArray := ByteArray.empty
  programDigest : Ixon.Address := Ixon.Address.blake3Pure ByteArray.empty
  artifactFormatVersion : Nat := Aiur.Artifact.formatVersion
  chosenMaxDegree : Nat := 3
  groupCount : Nat := 0

/-- Lowercase hexadecimal BLAKE3 (`Ixon.Address.blake3Pure`). -/
def blake3Hex (bytes : ByteArray) : String :=
  (Ixon.Address.blake3Pure bytes).toHex

/-- JSON pin (`PACKAGE.ixa.pin.json`, format `"ixcc-aiur-pin/1"`) recording the
closure/equations digests, roots, export index, entry, arguments, program-only
digest (`program_blake3`), and full package digest (`package_blake3`) checked by
`ixcc_prove --pin`. -/
def pinJson (closure : ByteArray) (equations? : Option ByteArray) (roots : List String)
    (exportIdx : Nat) (entry : String) (args : List Nat) (c : Compiled) : Lean.Json :=
  Lean.Json.mkObj [
    ("format", "ixcc-aiur-pin/1"),
    ("closure_blake3", blake3Hex closure),
    ("equations_blake3", match equations? with
      | some eq => .str (blake3Hex eq)
      | none => .null),
    ("roots", Lean.toJson roots),
    ("export", exportIdx),
    ("entry", entry),
    ("args", Lean.toJson args),
    ("artifact_format_version", c.artifactFormatVersion),
    ("program_bytes", c.programBytes.size),
    ("program_blake3", c.programDigest.toHex),
    ("package_bytes", c.bytes.size),
    ("package_blake3", c.digest.toHex)]

/-- Compile `l` once (`compileOptimized` or quotient-aware `DegreeBudget.compileQuotientAware`
+ parallel `Trace.exportPlanPar`), returning chip stats, the serialized `.ixa` artifact,
and the program-only package bytes with their BLAKE3 digests.
Defaults to a reusable `IXAIURP\0` program package (`ArtifactKind.program`). -/
def compilePackage (l : Linked)
    (kind : CompiledCert.ArtifactKind := .program)
    (args : List Nat := [])
    (config : Aiur.Optimized.Config := {})
    (groups : List (String × List String) := [])
    (degreeBudget : Bool := false)
    (logBlowup : Nat := 2) : Except String Compiled := do
  let cp ←
    Aiur.Trace.compileAndReplayPar l.prepared.environment.source l.prepared.entries
      config degreeBudget logBlowup Aiur.Optimized.DegreeBudget.v6ExtDegree false
  let (artifact, replays, chosenMaxDegree) := (cp.artifact, cp.replays, cp.maxChosenDegree)
  let execution ← l.prepared.exportExecutionFromInlined cp.program cp.typechecked
  let chips := artifact.system.chips.map fun c =>
    (c.name, c.numVars, c.sends.length, c.memory.length)
  let physical ← Aiur.Optimized.Physical.prepare artifact
  let (execution, trace) ← Aiur.Trace.exportPreparedPlanWithEncoding .narrow modulus ZMod.val
    cp.program artifact physical execution groups (some replays)
  let programBytes ← Aiur.Artifact.package execution modulus ZMod.val none
  let bytes ← match kind with
    | .program => Aiur.Artifact.package execution modulus ZMod.val (some trace)
    | .execution => Aiur.Artifact.execution execution modulus ZMod.val (some trace) args [] #[]
  return {
    chips, kind, bytes
    digest := Ixon.Address.blake3Pure bytes
    programBytes
    programDigest := Ixon.Address.blake3Pure programBytes
    artifactFormatVersion := Aiur.Artifact.formatVersion
    chosenMaxDegree
    groupCount := groups.length
  }

/-- Per chip of the compiled circuits: name, columns, call lookups, memory
lookups (before grouping and the depth pass). -/
def chipStats (l : Linked) (config : Aiur.Optimized.Config := {})
    (degreeBudget : Bool := false) (logBlowup : Nat := 2) :
    Except String (List (String × Nat × Nat × Nat)) := do
  let compiled ←
    if degreeBudget then
      (·.artifact) <$> Aiur.Optimized.DegreeBudget.compileQuotientAware l.prepared logBlowup config
        Aiur.Optimized.DegreeBudget.v6ExtDegree false
    else
      l.prepared.compileOptimized config
  return chipSummaryOf compiled

/-- The reusable program package (`IXAIURP\0`) for the linked entry: compiled
program and certified trace plan, independent of any invocation's arguments. -/
def programPackage (l : Linked) (config : Aiur.Optimized.Config := {})
    (groups : List (String × List String) := []) : Except String ByteArray :=
  (·.bytes) <$> compilePackage l .program [] config groups

/-- The execution package (`IXAIURX\0`) for the linked entry on `args`: the
compiled program, its circuits, and one invocation. No hint data. -/
def package (l : Linked) (args : List Nat) (config : Aiur.Optimized.Config := {})
    (groups : List (String × List String) := []) : Except String ByteArray :=
  (·.bytes) <$> compilePackage l .execution args config groups

/-! ## Typed / Unboxed Lowering Path (`TypedLower` + `CircuitSchedule` + Typed Passes) -/

/-- Extract the originating source constant id of a `Fir` global key, following
specialization (`spec`), dead-parameter worker (`worker`), and root entry
(`entry`) wrappers back to the annotated source definition. -/
def gkeySourceCId? : IxCC.Key.GKey → Option IxCC.Src.CId
  | .const c _ | .byName c _ => some c
  | .spec g _ | .worker g _ | .entry g _ => gkeySourceCId? g
  | .recStar _ _ | .wrapper _ _ | .lam _ _ | .dispatch _ => none

/-- Extract the originating source constant id for chip-group inheritance, also
following lifted closures (`.lam`) and recursor wrappers (`.recStar`) so all
helper chips spawned from a grouped function co-pack in the same chip group. -/
def gkeyGroupCId? : IxCC.Key.GKey → Option IxCC.Src.CId
  | .const c _ | .byName c _ | .recStar c _ => some c
  | .spec g _ | .worker g _ | .entry g _ | .lam g _ => gkeyGroupCId? g
  | .wrapper _ _ | .dispatch _ => none

/-- Look up the `Ixon.Address` of a `Fir` function's originating source
declaration in `src`, if any. -/
def funAddress? (src : Src.Program) (fd : Fir.Fun) : Option Ixon.Address :=
  (gkeySourceCId? fd.key).bind fun cid => (src.entry? cid).map (·.addr)

/-- Look up the `Ixon.Address` for chip-group inheritance (including `.lam`/`.recStar`). -/
def funGroupAddress? (src : Src.Program) (fd : Fir.Fun) : Option Ixon.Address :=
  (gkeyGroupCId? fd.key).bind fun cid => (src.entry? cid).map (·.addr)

/-! ## Prover-side demand advice (`PACKAGE.ixa.demand.json`)

The compiled IxVM loads only the assumed constants a claim needs (Channel 8). The prover
finds that set from one eager execution by reading the calls of the environment lookup out
of the execution's query tables: `Ix.Kernel.KeyTrie.find?`, and `Ix.Kernel.RoleTrie.findGo`
to decode role keys. The functions below record, for those designated constants, which
compiled Aiur functions they became and where each binder of the constant landed among the
function's parameters, so the prover reads those tables by name instead of guessing them
from the call graph.

The record is resolved by Ixon address (the closure's name table gives the address of each
designated name) and by the `Fir` key of every function (`funAddress?`), after every pass
that renames, clones or outlines functions: clones from `PolyFunSpecialize` keep their key,
`SplitFastpath` outlines into join points of the same function, and grouping changes chips,
not functions. A designated constant with no function in the final program (inlined at all
of its call sites, or pruned) is recorded with an error, and the prover refuses to guess.

It is advice for the prover only. It is not part of the package, its digest or the
verifying key, and nothing a verifier checks reads it. A wrong record can make the prover
load too few assumed bodies (the claim is then rejected and the prover runs eagerly) or too
many (a performance loss), never a false acceptance. -/

/-- A designated constant of the verifier: its role for the prover, its Lean name, and the
names of its binders in declaration order (the prover finds the parameters it reads by
these names). -/
structure DemandProbe where
  role : String
  name : String
  binders : List String
  deriving Repr, Inhabited

/-- The compiled IxVM's environment lookups (`IxCK/Kernel/Env/KeyTrie.lean`):
`KeyTrie.find? {md} {α} (t : KeyTrie md α) : Key md → Option α` and
`RoleTrie.findGo {α} : Nat → Role → RoleTrie α → Option α`. -/
def ixvmDemandProbes : List DemandProbe := [
  { role := "key_find", name := "Ix.Kernel.KeyTrie.find?", binders := ["md", "α", "t", "k"] },
  { role := "role_find", name := "Ix.Kernel.RoleTrie.findGo", binders := ["α", "idx", "r", "t"] }]

/-- Where one binder of a designated constant went in a compiled function. -/
inductive BinderSource where
  /-- The whole value is parameter `i` of the function. -/
  | param (i : Nat)
  /-- A specialisation fixed it to a known value without holes. -/
  | fixed
  /-- A specialisation fixed it to a known constructor tree whose holes are these parameters. -/
  | partialArg (holes : List Nat)
  /-- A dead-parameter worker removed it. -/
  | dropped
  deriving Repr, BEq, Inhabited

def BinderSource.toJson : BinderSource → Lean.Json
  | .param i => Lean.Json.mkObj [("param", i)]
  | .fixed => Lean.Json.mkObj [("fixed", true)]
  | .partialArg hs => Lean.Json.mkObj [("partial", Lean.toJson hs)]
  | .dropped => Lean.Json.mkObj [("dropped", true)]

/-- The holes of a specialisation argument, in order (`none` past a generous node budget). -/
def argKeyHoles (a : IxCC.Key.ArgKey) : Option (List Nat) := Id.run do
  let mut out : List Nat := []
  let mut stack : List IxCC.Key.ArgKey := [a]
  for _ in [0:100000] do
    match stack with
    | [] => return some out.reverse
    | x :: rest =>
      stack := rest
      match x with
      | .hole i => out := i :: out
      | .con _ args => stack := args ++ stack
      | .glob _ | .lit _ => pure ()
  return none

private def specArgSource (a : IxCC.Key.ArgKey) : BinderSource :=
  match a with
  | .hole i => .param i
  | other =>
    match argKeyHoles other with
    | some [] => .fixed
    | some hs => .partialArg hs
    | none => .partialArg []

private def keepPositions (keep : List Bool) : List BinderSource :=
  (keep.foldl (init := (([] : List BinderSource), 0)) fun (acc, i) b =>
    if b then (.param i :: acc, i + 1) else (.dropped :: acc, i)).1.reverse

/-- Where each binder of the base constant lands among the parameters of a function keyed
`k` with `n` parameters, through specialisations (`spec`: an argument that is a hole is a
parameter, any other is a known value) and dead-parameter workers (`worker`), together with
the base constant's parameter count. `none` for keys that are not a constant or a chain of
specialisations and workers of one (and past `fuel` links). -/
def binderSources : Nat → IxCC.Key.GKey → Nat → Option (List BinderSource × Nat)
  | 0, _, _ => none
  | _ + 1, .const _ _, n | _ + 1, .byName _ _, n => some ((List.range n).map .param, n)
  | fuel + 1, .spec g args, _ => do
    let (inner, base) ← binderSources fuel g args.length
    let mapped ← inner.mapM fun s =>
      match s with
      | .param j => args[j]?.map specArgSource
      | other => some other
    return (mapped, base)
  | fuel + 1, .worker g keep, _ => do
    let (inner, base) ← binderSources fuel g keep.length
    let positions := keepPositions keep
    let mapped ← inner.mapM fun s =>
      match s with
      | .param j => positions[j]?
      | other => some other
    return (mapped, base)
  | _ + 1, _, _ => none

/-- The record of one designated constant: every `Fir` function whose key resolves to its
address, with the compiled function it became and where its binders went. -/
def demandProbeJson (named : Std.HashMap String Ixon.Address) (src : Src.Program)
    (P : Fir.Program) (finalFns : Std.HashMap String Lower.Fn) (p : DemandProbe) : Lean.Json :=
  let base : List (String × Lean.Json) :=
    [("role", p.role), ("constant", p.name), ("binders", Lean.toJson p.binders)]
  match named[p.name]? with
  | none =>
    Lean.Json.mkObj (base ++ [("status", Lean.Json.str "error"),
      ("reason", Lean.Json.str "the closure's name table has no constant of this name")])
  | some addr =>
    let insts := P.funList.filter fun (_, fd) => funAddress? src fd == some addr
    let instJson := insts.map fun (fid, fd) =>
      let fname := funName fid
      let qname := qualified fname
      let fin? := finalFns[fname]?
      let srcs? := binderSources 16 fd.key fd.params.length
      let reason? : Option String :=
        match fin?, srcs? with
        | none, _ => some "no function of this name in the final program (inlined or pruned)"
        | some _, none => some s!"cannot map the binders through key {fd.key.render}"
        | some f, some (srcs, baseN) =>
          if baseN != p.binders.length then
            some s!"the base constant has {baseN} parameters, the probe names {p.binders.length} binders"
          else if f.params.length != fd.params.length then
            some s!"parameter count changed after lowering (Fir {fd.params.length}, Aiur {f.params.length})"
          else if srcs.any (fun s => match s with | .param i => i ≥ fd.params.length | _ => false) then
            some "a binder maps past the function's parameters"
          else none
      Lean.Json.mkObj [
        ("function", qname),
        ("fid", fid),
        ("key", fd.key.render),
        ("fir_params", fd.params.length),
        ("aiur_params", match fin? with | some f => Lean.toJson f.params.length | none => .null),
        ("inline", match fin? with | some f => Lean.toJson f.isInline | none => .null),
        ("binder_sources", match srcs? with
          | some (srcs, _) => Lean.Json.arr (srcs.map BinderSource.toJson).toArray
          | none => .null),
        ("usable", reason?.isNone),
        ("reason", match reason? with | some r => Lean.Json.str r | none => .null)]
    let usable := insts.filter fun (fid, fd) =>
      (finalFns[funName fid]?).isSome &&
        match binderSources 16 fd.key fd.params.length with
        | some (_, baseN) => baseN == p.binders.length
        | none => false
    let (status, reason) : String × Lean.Json :=
      if insts.isEmpty then
        ("error", .str "no Fir function has this constant's address (inlined before Fir)")
      else if usable.isEmpty then
        ("error", .str "no surviving function of this constant is usable (see instances)")
      else ("ok", .null)
    Lean.Json.mkObj (base ++ [
      ("address", Lean.Json.str (toString addr)),
      ("status", Lean.Json.str status),
      ("reason", reason),
      ("instances", Lean.Json.arr instJson.toArray)])

/-- The demand advice for a compiled program (`PACKAGE.ixa.demand.json`, format
`"ixcc-aiur-demand/1"`), or `none` when none of the designated constants is in the closure
(a program that is not the compiled IxVM). Bound to the package by its digest; the prover
refuses a record whose digest differs from the artifact it loads. -/
def demandAdviceJson (env : Ixon.V3.Env) (src : Src.Program) (P : Fir.Program)
    (fns : List Lower.Fn) (entry : String) (c : Compiled)
    (probes : List DemandProbe := ixvmDemandProbes) : Except String (Option Lean.Json) := do
  let named ← Src.AutoHints.extractNamedMap env
  if probes.all (fun p => (named[p.name]?).isNone) then return none
  let finalFns : Std.HashMap String Lower.Fn :=
    fns.foldl (init := {}) fun m f => if m.contains f.name then m else m.insert f.name f
  return some <| Lean.Json.mkObj [
    ("format", "ixcc-aiur-demand/1"),
    ("note", "prover-side advice: not part of the package, its digest or the verifying key"),
    ("entry", entry),
    ("program_blake3", c.programDigest.toHex),
    ("package_blake3", c.digest.toHex),
    ("probes", Lean.Json.arr (probes.map (demandProbeJson named src P finalFns)).toArray)]

private def addToGroup (groups : List (String × List String)) (groupName chipName : String) :
    List (String × List String) :=
  match groups with
  | [] => [(groupName, [chipName])]
  | (g, chips) :: rest =>
    if g == groupName then
      if chips.contains chipName then (g, chips) :: rest
      else (g, chips ++ [chipName]) :: rest
    else
      (g, chips) :: addToGroup rest groupName chipName

/-- Parse the `Fir.FunId` of a `ptrEq` slow-path companion function (`f<fid>_slow`). -/
private def parseSlowFunFid? (nm : String) : Option Nat :=
  if nm.startsWith "f" then
    match (nm.drop 1).toString.splitOn "_" with
    | [fidStr, "slow"] => fidStr.toNat?
    | _ => none
  else none

/-- Parse the owning `Fir.FunId` of a lowered function (`f<fid>`, `f<fid>_slow`) or lifted join
point (`j<fid>_<uid>`). -/
private def parseOwnerFid? (nm : String) : Option Nat :=
  if nm.startsWith "f" then
    match (nm.drop 1).toString.splitOn "_" with
    | [fidStr] => fidStr.toNat?
    | [fidStr, "slow"] => fidStr.toNat?
    | _ => none
  else if nm.startsWith "j" then
    match (nm.drop 1).toString.splitOn "_" with
    | fidStr :: _ :: _ => fidStr.toNat?
    | _ => none
  else none

private def removeFromGroups (groups : List (String × List String)) (chipName : String) :
    List (String × List String) :=
  groups.filterMap fun (g, chips) =>
    let chips' := chips.filter (· != chipName)
    if chips'.isEmpty then none else some (g, chips')

/-- Resolve address-keyed `sched.byAddress` directives against `(src, P)`:
1. Any `Fir.FunId` not already overridden in `sched.byFun` whose source address
   appears in `sched.byAddress` gets its `FnSchedule` added to `byFun` so
   `TypedLower`, `PartialEval`, and `FieldLower` honor all per-function attributes.
2. Any resolved `FnSchedule` (from `byFun` or `byAddress`, including `.lam` and
   `.recStar` via `funGroupAddress?`) with `group := some g` registers its
   non-inlined chip `Prog::f<fid>` under group `g`. -/
def resolveSchedule (src : Src.Program) (P : Fir.Program)
    (sched : Schedule.CircuitSchedule) : Schedule.CircuitSchedule :=
  let byAddrMap : Std.HashMap Ixon.Address Schedule.FnSchedule :=
    sched.byAddress.foldl (init := {}) fun m (a, fs) =>
      if m.contains a then m else m.insert a fs
  let byFunMap0 : Std.HashMap Fir.FunId Schedule.FnSchedule :=
    sched.byFun.foldl (init := {}) fun m (fid, fs) =>
      if m.contains fid then m else m.insert fid fs
  let (newByFunRev, byFunMap) :=
    P.funList.foldl (init := (([] : List (Fir.FunId × Schedule.FnSchedule)), byFunMap0))
      fun (accRev, fm) (fid, fd) =>
        if fm.contains fid then (accRev, fm)
        else
          match (funAddress? src fd).bind (fun a => byAddrMap[a]?) with
          | some fs => ((fid, fs) :: accRev, fm.insert fid fs)
          | none => (accRev, fm)
  let resolvedByFun := sched.byFun ++ newByFunRev.reverse
  let sched1 : Schedule.CircuitSchedule := { sched with byFun := resolvedByFun }
  let (grpOrderRev0, grpMap0) :=
    sched.groups.foldl
      (init := (([] : List String), ({} : Std.HashMap String (Std.HashSet String × List String))))
      fun (ordRev, gm) (g, ms) =>
        let (seen, rev) :=
          match gm[g]? with
          | some pair => pair
          | none => ({}, [])
        let (seen', rev') := ms.foldl (init := (seen, rev)) fun (s, r) m =>
          if s.contains m then (s, r) else (s.insert m, m :: r)
        let ordRev' := if gm.contains g then ordRev else g :: ordRev
        (ordRev', gm.insert g (seen', rev'))
  let (grpOrderRev, grpMap) :=
    P.funList.foldl (init := (grpOrderRev0, grpMap0)) fun (ordRev, gm) (fid, fd) =>
      let fs : Schedule.FnSchedule :=
        match byFunMap[fid]? with
        | some f => f
        | none =>
          match (funGroupAddress? src fd).bind (fun a => byAddrMap[a]?) with
          | some f => f
          | none => {}
      match fs.group with
      | some grp =>
        if TypedRep.shouldInlineFun P sched1 fid fd then (ordRev, gm)
        else
          let chip := qualified (funName fid)
          match gm[grp]? with
          | some (seen, rev) =>
            if seen.contains chip then (ordRev, gm)
            else (ordRev, gm.insert grp (seen.insert chip, chip :: rev))
          | none =>
            (grp :: ordRev, gm.insert grp (({} : Std.HashSet String).insert chip, [chip]))
      | none => (ordRev, gm)
  let resolvedGroups :=
    grpOrderRev.reverse.filterMap fun g =>
      grpMap[g]?.map fun (_, rev) => (g, rev.reverse)
  { sched1 with groups := resolvedGroups }

/-- Propagate `fs.group` from every grouped `Fir.FunId` (including `.lam` /
`.recStar`) onto surviving non-inlined `Prog::f<fid>`, `Prog::f<fid>_slow`, and
non-hot lifted join points `Prog::j<fid>_<uid>` in `fns`. Any `ptrEq` fast-path
wrapper `Prog::f<fid>` (identified by `f<fid>_slow`) is isolated in the narrow
`"ixvm_ptreq_fast"` group so `ptrEq` hits never pay slow-path width, while
`Prog::f<fid>_slow` inherits `fid`'s original scheduled group. Lifted join points
of `ixvm_hot_*` or single-owner pinned groups stay ungrouped so cold outlined arms
never contaminate pinned hot singletons. -/
def propagateGroupsToLiftedJps (src : Src.Program) (P : Fir.Program)
    (resolvedSched : Schedule.CircuitSchedule) (fns : List Lower.Fn) :
    List (String × List String) :=
  let wrappedFids : Std.HashSet Nat :=
    fns.foldl (init := {}) fun s func =>
      match parseSlowFunFid? func.name with
      | some fid => s.insert fid
      | none => s
  let byFunMap : Std.HashMap Fir.FunId Schedule.FnSchedule :=
    resolvedSched.byFun.foldl (init := {}) fun m (fid, fs) =>
      if m.contains fid then m else m.insert fid fs
  let byAddrMap : Std.HashMap Ixon.Address Schedule.FnSchedule :=
    resolvedSched.byAddress.foldl (init := {}) fun m (a, fs) =>
      if m.contains a then m else m.insert a fs
  let fidToGroup : Std.HashMap Nat String :=
    P.funList.foldl (init := {}) fun m (fid, fd) =>
      let fs : Schedule.FnSchedule :=
        match byFunMap[fid]? with
        | some f => f
        | none =>
          match (funGroupAddress? src fd).bind (fun a => byAddrMap[a]?) with
          | some f => f
          | none => {}
      match fs.group with
      | some grp => m.insert fid grp
      | none => m
  let grpOwnerCount : Std.HashMap String Nat :=
    fidToGroup.fold (init := {}) fun m _ grp => m.insert grp (m.getD grp 0 + 1)
  let baseGroups :=
    wrappedFids.fold (init := resolvedSched.groups) fun acc fid =>
      removeFromGroups acc (qualified (funName fid))
  let withFastWrappers :=
    fns.foldl (init := baseGroups) fun acc func =>
      if func.isInline then acc
      else
        match parseOwnerFid? func.name with
        | some fid =>
          if func.name == funName fid && wrappedFids.contains fid then
            addToGroup acc "ixvm_ptreq_fast" (qualified func.name)
          else acc
        | none => acc
  if fidToGroup.isEmpty then withFastWrappers
  else
    fns.foldl (init := withFastWrappers) fun acc func =>
      if func.isInline then acc
      else
        match (parseOwnerFid? func.name).bind (fun fid => fidToGroup[fid]?.map (fun g => (fid, g))) with
        | some (fid, grp) =>
          if func.name == funName fid && wrappedFids.contains fid then acc
          else if func.name.startsWith "j" &&
              (grp.startsWith "ixvm_hot_" || grpOwnerCount.getD grp 0 ≤ 1) then acc
          else addToGroup acc grp (qualified func.name)
        | none => acc

/-- Intern an `ArithExpr` into a per-chip deduplicated DAG node table `(map, nextId)`,
matching the node-sharing count used by Protocol v6's `ConstraintGraph`. -/
private def internPolyCount {FieldTy : Type} (encode : FieldTy → Nat)
    (st : Std.HashMap (Nat × Nat × Nat) Nat × Nat) :
    Aiur.Circuit.ArithExpr FieldTy → (Std.HashMap (Nat × Nat × Nat) Nat × Nat) × Nat
  | .const x =>
    let k := (0, encode x, 0)
    match st.1[k]? with
    | some id => (st, id)
    | none => let id := st.2; ((st.1.insert k id, id + 1), id)
  | .var v =>
    let k := (1, v, 0)
    match st.1[k]? with
    | some id => (st, id)
    | none => let id := st.2; ((st.1.insert k id, id + 1), id)
  | .add a b =>
    let (st1, ia) := internPolyCount encode st a
    let (st2, ib) := internPolyCount encode st1 b
    let k := (2, ia, ib)
    match st2.1[k]? with
    | some id => (st2, id)
    | none => let id := st2.2; ((st2.1.insert k id, id + 1), id)
  | .sub a b =>
    let (st1, ia) := internPolyCount encode st a
    let (st2, ib) := internPolyCount encode st1 b
    let k := (3, ia, ib)
    match st2.1[k]? with
    | some id => (st2, id)
    | none => let id := st2.2; ((st2.1.insert k id, id + 1), id)
  | .mul a b =>
    let (st1, ia) := internPolyCount encode st a
    let (st2, ib) := internPolyCount encode st1 b
    let k := (4, ia, ib)
    match st2.1[k]? with
    | some id => (st2, id)
    | none => let id := st2.2; ((st2.1.insert k id, id + 1), id)

/-- Exact deduplicated polynomial DAG node count and constraint count `(nodes, zeros)`
for one compiled chip, used to bound grouped circuits well below `u16` (`65,535`). -/
private def chipPolyCounts {FieldTy : Type} (encode : FieldTy → Nat)
    (c : Aiur.Circuit.Chip FieldTy) : Nat × Nat := Id.run do
  let mut st : Std.HashMap (Nat × Nat × Nat) Nat × Nat := ({}, 0)
  for p in c.constraints do
    st := (internPolyCount encode st p).1
  for s in c.sends do
    st := (internPolyCount encode st s.enable).1
    for w in s.args do
      for p in w.words do
        st := (internPolyCount encode st p).1
  for m in c.memory do
    st := (internPolyCount encode st m.enable).1
    st := (internPolyCount encode st m.address).1
    for p in m.value.words do
      st := (internPolyCount encode st p).1
  for p in c.output.words do
    st := (internPolyCount encode st p).1
  return (st.2, c.constraints.length)

/-- Exact per-chip grouping cost metrics used by `splitOversizedGroups` and
`buildAutoGroups` to bound both Protocol v6 `u16` DAG size and grouped stage-1
column width `W1 = max(shared) + sum(privLifted)`. -/
structure ChipGroupMetrics where
  nodes : Nat := 0
  zeros : Nat := 0
  privLifted : Nat := 0
  shared : Nat := 0
  maxDeg : Nat := 2
  deriving Inhabited

/-- Compute exact per-chip DAG size (`nodes`, `zeros`), maximum constraint degree,
and `Aiur.Optimized.Grouping` `private + lifted` vs `shared` column split. -/
private def chipGroupMetricsOf {FieldTy : Type} [Field FieldTy] [DecidableEq FieldTy]
    (encode : FieldTy → Nat) (c : Aiur.Circuit.Chip FieldTy) : ChipGroupMetrics := Id.run do
  let (nodes, zeros) := chipPolyCounts encode c
  let maxDeg := c.constraints.foldl (fun acc p => max acc p.degree) 2
  let act := Aiur.Optimized.Activation.compile c
  let selector := c.numVars
  let constraintCap := if maxDeg > 3 then 5 else 3
  let args : List (Aiur.Circuit.ArithExpr FieldTy) :=
    match Aiur.Optimized.Grouping.messages (fun _ => .ok 0) act with
    | .ok (provided, actReq) => provided ++ actReq.flatMap (·.args)
    | .error _ => []
  let privCols : List Nat :=
    (Aiur.Optimized.Grouping.privateColumns act selector args constraintCap).toOption.getD
      (List.range act.numVars)
  let mut seen : Std.HashMap UInt64 (List (Aiur.Circuit.ArithExpr FieldTy)) := {}
  let mut lifted : Nat := 0
  for p in args do
    if p.degree ≥ 2 then
      let k := Aiur.Optimized.Grouping.equationKey p
      let bkt := seen.getD k []
      if !bkt.contains p then
        seen := seen.insert k (p :: bkt)
        if (Aiur.Optimized.Grouping.selectArgument selector privCols p).degree > 2 then
          lifted := lifted + 1
  let privLifted := privCols.length + lifted
  let shared := act.numVars - privCols.length
  return { nodes, zeros, privLifted, shared, maxDeg }

private def chipGroupMetricsMapOf {FieldTy : Type} [Field FieldTy] [DecidableEq FieldTy]
    (encode : FieldTy → Nat) (chips : List (Aiur.Circuit.Chip FieldTy)) :
    Std.HashMap String ChipGroupMetrics :=
  chips.foldl (init := {}) fun m c => m.insert c.name (chipGroupMetricsOf encode c)

private def chipGroupMetricsMapParIO {FieldTy : Type} [Field FieldTy] [DecidableEq FieldTy]
    (encode : FieldTy → Nat) (chips : List (Aiur.Circuit.Chip FieldTy)) :
    IO (Std.HashMap String ChipGroupMetrics) := do
  let arr := chips.toArray
  if arr.size < 16 then
    return chipGroupMetricsMapOf encode chips
  let nWorkers := min 32 arr.size
  let chunk := (arr.size + nWorkers - 1) / nWorkers
  let mut tasks : Array (Task (Array (String × ChipGroupMetrics))) := #[]
  for w in [:nWorkers] do
    let lo := w * chunk
    if lo < arr.size then
      let hi := min arr.size (lo + chunk)
      tasks := tasks.push <| Task.spawn fun _ => Id.run do
        let mut out : Array (String × ChipGroupMetrics) := Array.emptyWithCapacity (hi - lo)
        for j in [lo:hi] do
          if h : j < arr.size then
            let c := arr[j]
            out := out.push (c.name, chipGroupMetricsOf encode c)
        return out
  let mut m : Std.HashMap String ChipGroupMetrics := {}
  for t in tasks do
    for (nm, met) in t.get do
      m := m.insert nm met
  return m

private def degClass (maxDeg : Nat) : Nat :=
  if maxDeg > 3 then 1 else 0

private def metricsOf (chipMetrics : Std.HashMap String ChipGroupMetrics)
    (nm : String) (cols : Nat) : ChipGroupMetrics :=
  chipMetrics.getD nm { nodes := 0, zeros := 0, privLifted := 1, shared := cols, maxDeg := 2 }

/-- Coarse logarithmic lookup band such that any two chips in bands `0..6`
automatically satisfy `maxLk ≤ 2 * minLk + 4`, preventing bucket fragmentation
when sorting by column width. -/
private def lookupBand (lk : Nat) : Nat :=
  if lk == 0 then 0
  else if lk ≤ 4 then 1
  else if lk ≤ 14 then 2
  else if lk ≤ 34 then 3
  else if lk ≤ 74 then 4
  else if lk ≤ 154 then 5
  else if lk ≤ 314 then 6
  else 7

private def effectiveGroupMemberCap (maxMembers minCols : Nat) : Nat :=
  if minCols ≤ 256 then maxMembers
  else if minCols ≤ 512 then min maxMembers 12
  else min maxMembers 8

/-- Partition any oversized (`> maxMembers`, `> maxGroupNodes`, `> maxGroupZeros`,
`> maxGroupLookups`), quotient-degree-mixed, wide-spread (`> 1.5× + 16`), width-bloated
(`estW1 > 1.35 * maxMemberCols + 16`), or outlier-bearing (`cols > maxColsPerMember`)
explicit chip group into width-, lookup-, degree-, and node-bounded sub-groups.
Preserves explicit singleton groups verbatim (pinning them out of `buildAutoGroups`),
and leaves giant outlier chips standalone so small helpers never pay for outlier widths
or risk overflowing the Protocol v6 `u16` verifying-key node limit.
Zero TCB: every emitted group is certified by `Aiur.Optimized.Grouping.preparePlan`. -/
def splitOversizedGroups
    (chips : List (String × Nat × Nat × Nat))
    (groups : List (String × List String))
    (maxMembers : Nat := 24)
    (maxColsPerMember : Nat := 1024)
    (chipMetrics : Std.HashMap String ChipGroupMetrics := {})
    (maxGroupNodes : Nat := 24000)
    (maxGroupZeros : Nat := 24000)
    (maxGroupLookups : Nat := 512)
    (maxMemberConstraintDeg : Nat := 5) : List (String × List String) × Std.HashSet String := Id.run do
  let chipMap : Std.HashMap String (Nat × Nat × Nat) :=
    chips.foldl (init := {}) fun m (nm, cols, calls, mem) => m.insert nm (cols, calls, mem)
  let mut out : List (String × List String) := []
  let mut pinnedSingles : Std.HashSet String := {}
  for (gName, members) in groups do
    let present := members.filterMap fun nm =>
      chipMap[nm]?.map fun (cols, calls, mem) => (nm, cols, calls, mem)
    if present.isEmpty then
      continue
    if present.length == 1 then
      if let some (nm, cols, calls, mem) := present.head? then
        pinnedSingles := pinnedSingles.insert nm
        let lk := calls + mem
        let cm := metricsOf chipMetrics nm cols
        if cm.maxDeg ≤ maxMemberConstraintDeg && lk ≥ 2 && cm.shared + cm.privLifted ≤ (135 * cols) / 100 + 16 then
          out := out ++ [(gName, [nm])]
      continue
    let totalNodes := present.foldl (fun acc (nm, cols, _, _) => acc + (metricsOf chipMetrics nm cols).nodes) 0
    let totalZeros := present.foldl (fun acc (nm, cols, _, _) => acc + (metricsOf chipMetrics nm cols).zeros) 0
    let totalLookups := present.foldl (fun acc (_, _, calls, mem) => acc + calls + mem) 0
    let minPresentCols := present.foldl (fun acc (_, cols, _, _) => min acc cols) maxColsPerMember
    let maxPresentCols := present.foldl (fun acc (_, cols, _, _) => max acc cols) 0
    let minPresentLk := present.foldl (fun acc (_, _, calls, mem) => min acc (calls + mem)) maxGroupLookups
    let maxPresentLk := present.foldl (fun acc (_, _, calls, mem) => max acc (calls + mem)) 0
    let maxShared := present.foldl (fun acc (nm, cols, _, _) => max acc (metricsOf chipMetrics nm cols).shared) 0
    let totalPriv := present.foldl (fun acc (nm, cols, _, _) => acc + (metricsOf chipMetrics nm cols).privLifted) 0
    let estW1 := maxShared + totalPriv
    let firstDeg := match present.head? with
      | some (nm, cols, _, _) => degClass (metricsOf chipMetrics nm cols).maxDeg
      | none => 0
    let allSameDeg := present.all fun (nm, cols, _, _) =>
      degClass (metricsOf chipMetrics nm cols).maxDeg == firstDeg
    let allSameZeroLk := present.all fun (_, _, calls, mem) =>
      (calls + mem == 0) == (minPresentLk == 0)
    let keepCap := effectiveGroupMemberCap maxMembers minPresentCols
    if present.length ≤ keepCap &&
       present.all (fun (nm, cols, _, _) => cols ≤ maxColsPerMember && (metricsOf chipMetrics nm cols).maxDeg ≤ maxMemberConstraintDeg) &&
       totalNodes ≤ maxGroupNodes &&
       totalZeros ≤ maxGroupZeros &&
       totalLookups ≤ maxGroupLookups &&
       allSameDeg &&
       allSameZeroLk &&
       maxPresentCols ≤ (150 * minPresentCols) / 100 + 16 &&
       maxPresentLk ≤ 2 * minPresentLk + 4 &&
       estW1 ≤ (135 * maxPresentCols) / 100 + 16 then
      out := out ++ [(gName, present.map (·.1))]
    else
      let eligible := present.filter fun (nm, cols, calls, mem) =>
        let cm := metricsOf chipMetrics nm cols
        cm.maxDeg ≤ maxMemberConstraintDeg && cols ≤ maxColsPerMember && cm.nodes ≤ maxGroupNodes &&
          cm.zeros ≤ maxGroupZeros && calls + mem ≤ maxGroupLookups
      if eligible.length < 2 then
        continue
      let sorted := eligible.toArray.qsort fun a b =>
        let ma := metricsOf chipMetrics a.1 a.2.1
        let mb := metricsOf chipMetrics b.1 b.2.1
        let da := degClass ma.maxDeg
        let db := degClass mb.maxDeg
        let la := a.2.2.1 + a.2.2.2
        let lb := b.2.2.1 + b.2.2.2
        let ba := lookupBand la
        let bb := lookupBand lb
        if da != db then da < db
        else if ba != bb then ba < bb
        else if a.2.1 != b.2.1 then a.2.1 < b.2.1
        else if ma.privLifted != mb.privLifted then ma.privLifted < mb.privLifted
        else if la != lb then la < lb
        else a.1 < b.1
      let mut bucket : Array String := #[]
      let mut bucketDeg := 0
      let mut minCols := 0
      let mut maxCols := 0
      let mut minLookups := 0
      let mut maxLookups := 0
      let mut bucketNodes := 0
      let mut bucketZeros := 0
      let mut bucketLookups := 0
      let mut bucketShared := 0
      let mut bucketPriv := 0
      let mut subIdx := 0
      for (nm, cols, calls, mem) in sorted do
        let lk := calls + mem
        let cm := metricsOf chipMetrics nm cols
        let dc := degClass cm.maxDeg
        let effCap := effectiveGroupMemberCap maxMembers minCols
        let nextMinLk := min minLookups lk
        let nextMaxLk := max maxLookups lk
        let nextMaxCols := max maxCols cols
        let nextShared := max bucketShared cm.shared
        let nextPriv := bucketPriv + cm.privLifted
        let nextEstW1 := nextShared + nextPriv
        let compat :=
          !bucket.isEmpty &&
          bucket.size < effCap &&
          bucketDeg == dc &&
          ((minLookups == 0) == (lk == 0)) &&
          cols ≤ (150 * minCols) / 100 + 16 &&
          nextEstW1 ≤ (135 * nextMaxCols) / 100 + 16 &&
          nextMaxLk ≤ 2 * nextMinLk + 4 &&
          bucketNodes + cm.nodes ≤ maxGroupNodes &&
          bucketZeros + cm.zeros ≤ maxGroupZeros &&
          bucketLookups + lk ≤ maxGroupLookups
        if compat then
          bucket := bucket.push nm
          maxCols := nextMaxCols
          minLookups := nextMinLk
          maxLookups := nextMaxLk
          bucketNodes := bucketNodes + cm.nodes
          bucketZeros := bucketZeros + cm.zeros
          bucketLookups := bucketLookups + lk
          bucketShared := nextShared
          bucketPriv := nextPriv
        else
          if bucket.size ≥ 2 then
            out := out ++ [(s!"{gName}_{subIdx}", bucket.toList)]
            subIdx := subIdx + 1
          else if bucket.size == 1 && minLookups ≥ 2 &&
              bucketShared + bucketPriv ≤ (135 * maxCols) / 100 + 16 then
            out := out ++ [(s!"{gName}_c2_{subIdx}", bucket.toList)]
            subIdx := subIdx + 1
          bucket := #[nm]
          bucketDeg := dc
          minCols := cols
          maxCols := cols
          minLookups := lk
          maxLookups := lk
          bucketNodes := cm.nodes
          bucketZeros := cm.zeros
          bucketLookups := lk
          bucketShared := cm.shared
          bucketPriv := cm.privLifted
      if bucket.size ≥ 2 then
        out := out ++ [(s!"{gName}_{subIdx}", bucket.toList)]
      else if bucket.size == 1 && minLookups ≥ 2 &&
          bucketShared + bucketPriv ≤ (135 * maxCols) / 100 + 16 then
        out := out ++ [(s!"{gName}_c2_{subIdx}", bucket.toList)]
  return (out, pinnedSingles)

/-- Automatic width-, lookup-, quotient-degree-, and node-bounded chip grouping for
ungrouped non-entry `Prog::*` chips. Preserves all explicit `existing` groups and
`pinnedSingletons` first, sorts by `(degClass, lookupBand, cols, privLifted)`, keeps
0-lookup chips strictly separate from lookup-bearing chips, bounds width spread
(`≤ 1.5× + 16`), exact grouped stage-1 width (`estW1 ≤ 1.35 * maxCols + 16`), lookup
spread (`≤ 2× + 4`), member count, and cumulative DAG nodes / zeros / lookups so every
grouped circuit stays compact and well below `u16` (`65,535`).
Zero TCB: every emitted group is certified by `Aiur.Optimized.Grouping.preparePlan`. -/
def buildAutoGroups (entries : List String)
    (chips : List (String × Nat × Nat × Nat))
    (existing : List (String × List String))
    (maxMembers : Nat := 24)
    (maxColsPerMember : Nat := 1024)
    (chipMetrics : Std.HashMap String ChipGroupMetrics := {})
    (pinnedSingletons : Std.HashSet String := {})
    (maxGroupNodes : Nat := 24000)
    (maxGroupZeros : Nat := 24000)
    (maxGroupLookups : Nat := 512)
    (maxMemberConstraintDeg : Nat := 5) : List (String × List String) := Id.run do
  if maxMembers < 2 then return existing
  let mut used : Std.HashSet String := pinnedSingletons
  for e in entries do used := used.insert e
  for (_, cs) in existing do
    for c in cs do used := used.insert c
  let cands := (chips.filter fun (nm, cols, calls, mem) =>
    let cm := metricsOf chipMetrics nm cols
    nm.startsWith "Prog::" && cm.maxDeg ≤ maxMemberConstraintDeg && cols ≤ maxColsPerMember &&
      cm.nodes ≤ maxGroupNodes && cm.zeros ≤ maxGroupZeros &&
      calls + mem ≤ maxGroupLookups && !used.contains nm).toArray.qsort fun a b =>
      let ma := metricsOf chipMetrics a.1 a.2.1
      let mb := metricsOf chipMetrics b.1 b.2.1
      let da := degClass ma.maxDeg
      let db := degClass mb.maxDeg
      let la := a.2.2.1 + a.2.2.2
      let lb := b.2.2.1 + b.2.2.2
      let ba := lookupBand la
      let bb := lookupBand lb
      if da != db then da < db
      else if ba != bb then ba < bb
      else if a.2.1 != b.2.1 then a.2.1 < b.2.1
      else if ma.privLifted != mb.privLifted then ma.privLifted < mb.privLifted
      else if la != lb then la < lb
      else a.1 < b.1
  let mut groups := existing
  let mut bucket : Array String := #[]
  let mut bucketDeg := 0
  let mut minCols := 0
  let mut maxCols := 0
  let mut minLookups := 0
  let mut maxLookups := 0
  let mut bucketNodes := 0
  let mut bucketZeros := 0
  let mut bucketLookups := 0
  let mut bucketShared := 0
  let mut bucketPriv := 0
  let mut grpIdx := 0
  let mut singleIdx := 0
  for (nm, cols, calls, mem) in cands do
    let lk := calls + mem
    let cm := metricsOf chipMetrics nm cols
    let dc := degClass cm.maxDeg
    let effCap := effectiveGroupMemberCap maxMembers minCols
    let nextMinLk := min minLookups lk
    let nextMaxLk := max maxLookups lk
    let nextMaxCols := max maxCols cols
    let nextShared := max bucketShared cm.shared
    let nextPriv := bucketPriv + cm.privLifted
    let nextEstW1 := nextShared + nextPriv
    let compatible :=
      !bucket.isEmpty &&
      bucket.size < effCap &&
      bucketDeg == dc &&
      ((minLookups == 0) == (lk == 0)) &&
      cols ≤ (150 * minCols) / 100 + 16 &&
      nextEstW1 ≤ (135 * nextMaxCols) / 100 + 16 &&
      nextMaxLk ≤ 2 * nextMinLk + 4 &&
      bucketNodes + cm.nodes ≤ maxGroupNodes &&
      bucketZeros + cm.zeros ≤ maxGroupZeros &&
      bucketLookups + lk ≤ maxGroupLookups
    if compatible then
      bucket := bucket.push nm
      maxCols := nextMaxCols
      minLookups := nextMinLk
      maxLookups := nextMaxLk
      bucketNodes := bucketNodes + cm.nodes
      bucketZeros := bucketZeros + cm.zeros
      bucketLookups := bucketLookups + lk
      bucketShared := nextShared
      bucketPriv := nextPriv
    else
      if bucket.size ≥ 2 then
        groups := groups ++ [(s!"Prog::auto_grp_{grpIdx}", bucket.toList)]
        grpIdx := grpIdx + 1
      else if bucket.size == 1 && minLookups ≥ 2 &&
          bucketShared + bucketPriv ≤ (135 * maxCols) / 100 + 16 then
        groups := groups ++ [(s!"Prog::c2_single_{singleIdx}", bucket.toList)]
        singleIdx := singleIdx + 1
      bucket := #[nm]
      bucketDeg := dc
      minCols := cols
      maxCols := cols
      minLookups := lk
      maxLookups := lk
      bucketNodes := cm.nodes
      bucketZeros := cm.zeros
      bucketLookups := lk
      bucketShared := cm.shared
      bucketPriv := cm.privLifted
  if bucket.size ≥ 2 then
    groups := groups ++ [(s!"Prog::auto_grp_{grpIdx}", bucket.toList)]
  else if bucket.size == 1 && minLookups ≥ 2 &&
      bucketShared + bucketPriv ≤ (135 * maxCols) / 100 + 16 then
    groups := groups ++ [(s!"Prog::c2_single_{singleIdx}", bucket.toList)]
  return groups

/-- Automatic chip-grouping policy.
- `conservative`: `buildAutoGroups` unchanged (sequential next-fit over `Prog::*` chips with
  tight width, `W1`, and lookup-spread bounds).
- `balanced`: first-fit packing over `Prog::*` and non-IO library chips (except
  `Blake3::compress`) under the width/`W1`/lookup-spread bounds used for unprofiled chips by
  `GroupingSearch.coldCompatible` (`W1 ≤ 1.5 × max + 24`, `max ≤ 2 × min + 32`,
  `maxLookups ≤ 4 × minLookups + 16`).
- `shrink`: first-fit-decreasing packing that minimizes the circuit count for FRI-dominated
  proofs (wider width/lookup spreads, larger member caps, zero-lookup chips mixed with
  lookup-bearing chips), still bounded by quotient-degree class and cumulative DAG size.
Every emitted group is certified by `Aiur.Optimized.Grouping.preparePlan`, so the policy only
affects cost, never soundness. -/
inductive AutoGroupPolicy where
  | conservative
  | balanced
  | shrink
  deriving BEq, DecidableEq, Repr, Inhabited

def AutoGroupPolicy.name : AutoGroupPolicy → String
  | .conservative => "conservative"
  | .balanced => "balanced"
  | .shrink => "shrink"

def AutoGroupPolicy.ofString? : String → Option AutoGroupPolicy
  | "conservative" => some .conservative
  | "balanced" => some .balanced
  | "shrink" => some .shrink
  | _ => none

/-- Numeric bounds of a first-fit grouping policy. A chip of width `cols`, lookup count `lk`,
and metrics `cm` joins a bucket only if the bucket stays within the member cap (indexed by
its narrowest member), the width spread `max ≤ spanPct% × min + spanPad`, the estimated
stage-1 width `max(shared) + Σ privLifted ≤ w1Pct% × max + w1Pad`, the lookup spread
`maxLk ≤ lkMul × minLk + lkPad`, and the cumulative DAG node / zero / lookup caps. -/
structure AutoGroupLimits where
  smallCap : Nat
  mediumCap : Nat
  wideCap : Nat
  spanPct : Nat
  spanPad : Nat
  w1Pct : Nat
  w1Pad : Nat
  maxGroupEstW1 : Nat
  lkMul : Nat
  lkPad : Nat
  separateZeroLookups : Bool
  maxGroupNodes : Nat
  maxGroupZeros : Nat
  maxGroupLookups : Nat
  checkW1Ratio : Bool := true
  maxRowRatio : Nat := 0
  deriving Repr, Inhabited

/-- Member cap of a bucket whose narrowest member has `minCols` columns. -/
def AutoGroupLimits.memberCap (lim : AutoGroupLimits) (minCols : Nat) : Nat :=
  if minCols ≤ 256 then lim.smallCap
  else if minCols ≤ 512 then lim.mediumCap
  else lim.wideCap

def AutoGroupPolicy.limits (maxMembers : Nat) (profiledCold : Bool := false) :
    AutoGroupPolicy → AutoGroupLimits
  | .conservative =>
    { smallCap := maxMembers, mediumCap := min maxMembers 12, wideCap := min maxMembers 8
      spanPct := 150, spanPad := 16, w1Pct := 135, w1Pad := 16, maxGroupEstW1 := 1024
      lkMul := 2, lkPad := 4
      separateZeroLookups := true
      maxGroupNodes := 24000, maxGroupZeros := 24000, maxGroupLookups := 512 }
  | .balanced =>
    if profiledCold then
      { smallCap := max maxMembers 64, mediumCap := max maxMembers 32, wideCap := 16
        spanPct := 400, spanPad := 64, w1Pct := 200, w1Pad := 32, maxGroupEstW1 := 640
        lkMul := 8, lkPad := 32
        separateZeroLookups := false
        maxGroupNodes := 36000, maxGroupZeros := 36000, maxGroupLookups := 1024
        checkW1Ratio := false }
    else
      { smallCap := max maxMembers 48, mediumCap := max (maxMembers / 2) 20, wideCap := 12
        spanPct := 250, spanPad := 40, w1Pct := 180, w1Pad := 32, maxGroupEstW1 := 700
        lkMul := 4, lkPad := 16
        separateZeroLookups := true
        maxGroupNodes := 28000, maxGroupZeros := 28000, maxGroupLookups := 640 }
  | .shrink =>
    { smallCap := max maxMembers 96, mediumCap := max maxMembers 48, wideCap := 24
      spanPct := 500, spanPad := 96, w1Pct := 200, w1Pad := 32, maxGroupEstW1 := 768
      lkMul := 12, lkPad := 48
      separateZeroLookups := false
      maxGroupNodes := 44000, maxGroupZeros := 44000, maxGroupLookups := 1024
      checkW1Ratio := false }

/-- Whether a non-`Prog::*`, non-entry library chip may join an automatic group: every library
chip except the hot `Blake3::compress` circuit and host-facing `*IO::*` readers. -/
def autoGroupLibraryEligible (nm : String) : Bool :=
  nm != "Blake3::compress" && (nm.splitOn "IO::").length == 1

/-- Extract the `Prog::f<id>` parent chip name from a lifted join-point chip `Prog::j<id>_<uid>`. -/
def jpParentFunChip? (nm : String) : Option String :=
  if nm.startsWith "Prog::j" then
    let rest := (nm.drop 7).toString
    match rest.splitOn "_" with
    | fid :: _ :: _ =>
      if !fid.isEmpty && fid.all Char.isDigit then some s!"Prog::f{fid}" else none
    | _ => none
  else none

/-- Whether `nm` is a `Prog::*` runtime/arithmetic utility chip (such as `Prog::check_u56`,
`Prog::divmod_256_56`, `Prog::sub_borrow_56`, `Prog::mul_56`, `Prog::_ixvm_*`) rather than
a lowered user function (`Prog::f*`), join point (`Prog::j*`), entry (`Prog::main*`), or
one-shot aggregation header (`Prog::_aggregation_*`). -/
def isProgRuntimeHelper (nm : String) : Bool :=
  nm.startsWith "Prog::" &&
    !nm.startsWith "Prog::f" &&
    !nm.startsWith "Prog::j" &&
    !nm.startsWith "Prog::main" &&
    !nm.startsWith "Prog::_aggregation_"

/-- Static hot-chip classifier operating purely on the compiled `Aiur.Circuit.System` call graph
(zero runtime profile required). Marks narrow high-row inner loops and shared utilities so
width-expanding cold groups never inflate hot circuits, while excluding outer list-walking
drivers whose transitive call graph is large:
1. Inner recursive loops: chips in a recursive call cycle (`u` reaches `u` in `≥ 1` step)
   with narrow width (`numVars ≤ maxHotCols`, default `96`) and small transitive callee
   closure (`≤ maxLoopReach`, default `16`).
2. Every `Prog::*` runtime/arithmetic utility chip (`isProgRuntimeHelper`).
3. Narrow high-fan-in utilities (`inDegree ≥ hotInDegree`, default `8`, and `numVars ≤ maxHotCols`).
4. Any narrow chip (`numVars ≤ narrowCalleeCols`, default `64`) directly called by an inner
   loop, and any `Prog::j<fid>_*` join point whose parent `Prog::f<fid>` is statically hot. -/
def staticHotChipsOf {FieldTy : Type} (chips : List (Aiur.Circuit.Chip FieldTy))
    (hotInDegree : Nat := 8) (narrowCalleeCols : Nat := 64)
    (maxLoopReach : Nat := 16) (maxHotCols : Nat := 96) : Std.HashSet String := Id.run do
  let mut adj : Std.HashMap String (List String) := {}
  let mut chipCols : Std.HashMap String Nat := {}
  let mut inDeg : Std.HashMap String Nat := {}
  for c in chips do
    chipCols := chipCols.insert c.name c.numVars
    let callees := (c.sends.map (·.channel)).eraseDups
    adj := adj.insert c.name callees
    for dst in callees do
      if dst != c.name then
        inDeg := inDeg.insert dst (inDeg.getD dst 0 + 1)
  let mut innerLoops : Std.HashSet String := {}
  for c in chips do
    if c.numVars ≤ maxHotCols then
      let start := c.name
      let mut visited : Std.HashSet String := {}
      let mut stack : List String := []
      let mut isRec := false
      for w in adj.getD start [] do
        if w == start then
          isRec := true
        else if adj.contains w && !visited.contains w then
          visited := visited.insert w
          stack := w :: stack
      for _ in [0:chips.length] do
        if visited.size > maxLoopReach then break
        match stack with
        | [] => break
        | v :: rest =>
          stack := rest
          for w in adj.getD v [] do
            if w == start then
              isRec := true
            else if adj.contains w && !visited.contains w then
              visited := visited.insert w
              stack := w :: stack
      if isRec && visited.size ≤ maxLoopReach then
        innerLoops := innerLoops.insert start
  let mut hot : Std.HashSet String := innerLoops
  for c in chips do
    if isProgRuntimeHelper c.name ||
        (inDeg.getD c.name 0 ≥ hotInDegree && c.numVars ≤ maxHotCols) then
      hot := hot.insert c.name
  for r in innerLoops do
    for dst in adj.getD r [] do
      if chipCols.getD dst (narrowCalleeCols + 1) ≤ narrowCalleeCols then
        hot := hot.insert dst
  for c in chips do
    if let some parent := jpParentFunChip? c.name then
      if hot.contains parent then
        hot := hot.insert c.name
  return hot

/-- Grouping temperature tier of a chip:
- `cold`: low-row (`rows < coldRowThreshold`, default `64`) or unprofiled non-hot chips;
  packed directly up to `maxGroupEstW1` without the narrow-chip `w1Pct × max` bottleneck.
- `warm`: moderate-row (`coldRowThreshold ≤ rows < hotRowThreshold`, default `64..255`) chips
  when `--profile-rows` is supplied; packed in width-tight buckets (`w1Pct = 150`,
  `maxGroupEstW1 = 384`, `maxRowRatio = 4`).
- `hot`: high-row (`rows ≥ hotRowThreshold`, default `256`, or `staticHotChipsOf` when
  unprofiled); isolated as singletons under `.balanced`, or grouped only with equal-width,
  similar-row hot peers under `.shrink`. -/
inductive AutoGroupTier where
  | cold
  | warm
  | hot
  deriving BEq, DecidableEq, Repr, Inhabited

def AutoGroupTier.rank : AutoGroupTier → Nat
  | .cold => 0
  | .warm => 1
  | .hot => 2

/-- Optional per-chip execution row-count profile guiding 3-tier hot/warm/cold grouping. -/
structure AutoGroupProfile where
  rows? : Option (Std.HashMap String Nat) := none
  hotRowThreshold : Nat := 256
  coldRowThreshold : Nat := 64
  deriving Inhabited

/-- Parse per-chip execution row counts from a `trace-cells` JSON report (`callables` array
with `{callable, rows}`, `circuits` array with `{name, real_rows}`/`{name, rows}`, or a flat
`{chipName: rows}` object). Missing chips default to `0` (cold). -/
def parseProfileRowsJson (text : String) : Except String (Std.HashMap String Nat) := do
  let j ← Lean.Json.parse text
  let mut rows : Std.HashMap String Nat := {}
  if let .ok (.arr cs) := j.getObjVal? "callables" then
    for item in cs do
      if let (.ok nm, .ok r) := (item.getObjValAs? String "callable", item.getObjValAs? Nat "rows") then
        rows := rows.insert nm (max (rows.getD nm 0) r)
  if let .ok (.arr cs) := j.getObjVal? "circuits" then
    for item in cs do
      if let .ok nm := item.getObjValAs? String "name" then
        let r? := (item.getObjValAs? Nat "real_rows").toOption.orElse fun _ =>
          (item.getObjValAs? Nat "rows").toOption
        if let some r := r? then
          rows := rows.insert nm (max (rows.getD nm 0) r)
  if rows.isEmpty then
    match j with
    | .obj m =>
      for (k, v) in m.toList do
        if let .ok r := v.getNat? then
          rows := rows.insert k r
    | _ => throw "profile-rows: expected JSON object with 'callables', 'circuits', or {chip: rows}"
  if rows.isEmpty then
    throw "profile-rows: no chip row counts found in JSON"
  return rows

/-- Width-tight limits for warm moderate-row (`coldRowThreshold ≤ rows < hotRowThreshold`)
chips under profile-guided grouping. -/
def warmPeerLimits : AutoGroupLimits :=
  { smallCap := 16, mediumCap := 8, wideCap := 4
    spanPct := 175, spanPad := 24, w1Pct := 150, w1Pad := 24, maxGroupEstW1 := 384
    lkMul := 4, lkPad := 16
    separateZeroLookups := true
    maxGroupNodes := 24000, maxGroupZeros := 24000, maxGroupLookups := 512
    checkW1Ratio := true, maxRowRatio := 4 }

/-- Tight width- and row-count-preserving limits for grouping hot chips with equal-width,
similar-row hot peers under `AutoGroupPolicy.shrink`. -/
def hotPeerLimits : AutoGroupLimits :=
  { smallCap := 6, mediumCap := 4, wideCap := 2
    spanPct := 115, spanPad := 8, w1Pct := 120, w1Pad := 8, maxGroupEstW1 := 512
    lkMul := 2, lkPad := 4
    separateZeroLookups := true
    maxGroupNodes := 16000, maxGroupZeros := 16000, maxGroupLookups := 256
    checkW1Ratio := true, maxRowRatio := 2 }

/-- Running summary of one first-fit grouping bucket. -/
structure AutoGroupBucket where
  members : Array String := #[]
  tier : AutoGroupTier := .cold
  deg : Nat := 0
  zeroLk : Bool := false
  minCols : Nat := 0
  maxCols : Nat := 0
  minLk : Nat := 0
  maxLk : Nat := 0
  minRows : Nat := 0
  maxRows : Nat := 0
  nodes : Nat := 0
  zeros : Nat := 0
  lookups : Nat := 0
  shared : Nat := 0
  priv : Nat := 0
  deriving Inhabited

def AutoGroupBucket.single (nm : String) (tier : AutoGroupTier) (cols lk dc rows : Nat)
    (cm : ChipGroupMetrics) : AutoGroupBucket :=
  { members := #[nm], tier, deg := dc, zeroLk := lk == 0, minCols := cols, maxCols := cols
    minLk := lk, maxLk := lk, minRows := rows, maxRows := rows
    nodes := cm.nodes, zeros := cm.zeros, lookups := lk
    shared := cm.shared, priv := cm.privLifted }

def AutoGroupBucket.accepts (lim : AutoGroupLimits) (b : AutoGroupBucket)
    (tier : AutoGroupTier) (cols lk dc rows : Nat) (hasProfile : Bool)
    (cm : ChipGroupMetrics) : Bool :=
  let newMin := min b.minCols cols
  let newMax := max b.maxCols cols
  let newMinLk := min b.minLk lk
  let newMaxLk := max b.maxLk lk
  let newMinRows := min b.minRows rows
  let newMaxRows := max b.maxRows rows
  let estW1 := max b.shared cm.shared + b.priv + cm.privLifted
  b.tier == tier &&
  b.members.size < lim.memberCap newMin &&
  b.deg == dc &&
  (!lim.separateZeroLookups || b.zeroLk == (lk == 0)) &&
  newMax ≤ (lim.spanPct * newMin) / 100 + lim.spanPad &&
  (!lim.checkW1Ratio || estW1 ≤ (lim.w1Pct * newMax) / 100 + lim.w1Pad) &&
  estW1 ≤ lim.maxGroupEstW1 &&
  newMaxLk ≤ lim.lkMul * newMinLk + lim.lkPad &&
  (!hasProfile || lim.maxRowRatio == 0 || newMaxRows ≤ lim.maxRowRatio * newMinRows + 64) &&
  b.nodes + cm.nodes ≤ lim.maxGroupNodes &&
  b.zeros + cm.zeros ≤ lim.maxGroupZeros &&
  b.lookups + lk ≤ lim.maxGroupLookups

def AutoGroupBucket.push (b : AutoGroupBucket) (nm : String) (cols lk rows : Nat)
    (cm : ChipGroupMetrics) : AutoGroupBucket :=
  { b with
    members := b.members.push nm
    minCols := min b.minCols cols
    maxCols := max b.maxCols cols
    minLk := min b.minLk lk
    maxLk := max b.maxLk lk
    minRows := min b.minRows rows
    maxRows := max b.maxRows rows
    nodes := b.nodes + cm.nodes
    zeros := b.zeros + cm.zeros
    lookups := b.lookups + lk
    shared := max b.shared cm.shared
    priv := b.priv + cm.privLifted }

/-- Classify chip `nm` into `cold | warm | hot` using `profile.rows?` when supplied,
falling back to `hotChips` (`staticHotChipsOf`) when unprofiled. -/
def chipAutoGroupTier (profile : AutoGroupProfile) (hotChips : Std.HashSet String)
    (nm : String) : AutoGroupTier × Nat :=
  match profile.rows? with
  | some rowMap =>
    let r := rowMap.getD nm 0
    if r ≥ profile.hotRowThreshold then (.hot, r)
    else if r ≥ profile.coldRowThreshold then (.warm, r)
    else (.cold, r)
  | none =>
    if hotChips.contains nm then (.hot, 0) else (.cold, 0)

/-- First-fit-decreasing 3-tier (`cold` / `warm` / `hot`) automatic grouping of ungrouped
non-entry chips under `policy`, preserving all `existing` groups and `pinnedSingletons`.
- `.conservative`: delegates to `buildAutoGroups` unchanged.
- `.balanced`: isolates `.hot` chips as singletons (zero hot-chip width bloat), packs `.warm`
  chips in width-tight buckets (`warmPeerLimits`), and packs `.cold` chips aggressively
  (dropping the narrow `w1Pct × max` cap when profiled, bounded directly by `maxGroupEstW1`).
- `.shrink`: strictly separates `.cold`, `.warm`, and `.hot` tiers; packs `.cold` chips
  aggressively up to `maxGroupEstW1 = 768` (both profiled and unprofiled), packs `.warm`
  under `warmPeerLimits`, and merges `.hot` only with equal-width, similar-row hot peers
  under `hotPeerLimits`. -/
def buildAutoGroupsWithPolicy (policy : AutoGroupPolicy) (entries : List String)
    (chips : List (String × Nat × Nat × Nat))
    (existing : List (String × List String))
    (maxMembers : Nat := 24)
    (maxColsPerMember : Nat := 1024)
    (chipMetrics : Std.HashMap String ChipGroupMetrics := {})
    (pinnedSingletons : Std.HashSet String := {})
    (maxMemberConstraintDeg : Nat := 5)
    (hotChips : Std.HashSet String := {})
    (profile : AutoGroupProfile := {}) : List (String × List String) :=
  match policy with
  | .conservative =>
    buildAutoGroups entries chips existing maxMembers maxColsPerMember chipMetrics
      pinnedSingletons (maxMemberConstraintDeg := maxMemberConstraintDeg)
  | _ => Id.run do
    if maxMembers < 2 then return existing
    let hasProfile := profile.rows?.isSome
    let coldLim := policy.limits maxMembers hasProfile
    let limitsOf : AutoGroupTier → AutoGroupLimits
      | .cold => coldLim
      | .warm => warmPeerLimits
      | .hot => hotPeerLimits
    let mut used : Std.HashSet String := pinnedSingletons
    for e in entries do used := used.insert e
    for (_, cs) in existing do
      for c in cs do used := used.insert c
    let cands := (chips.filter fun (nm, cols, calls, mem) =>
      let (tier, _) := chipAutoGroupTier profile hotChips nm
      let cm := metricsOf chipMetrics nm cols
      let lim := limitsOf tier
      !(policy == .balanced && tier == .hot) &&
        (nm.startsWith "Prog::" || autoGroupLibraryEligible nm) &&
        cm.maxDeg ≤ maxMemberConstraintDeg && cols ≤ maxColsPerMember &&
        cm.nodes ≤ lim.maxGroupNodes && cm.zeros ≤ lim.maxGroupZeros &&
        calls + mem ≤ lim.maxGroupLookups && !used.contains nm).toArray.qsort fun a b =>
      let (ta, ra) := chipAutoGroupTier profile hotChips a.1
      let (tb, rb) := chipAutoGroupTier profile hotChips b.1
      let ma := metricsOf chipMetrics a.1 a.2.1
      let mb := metricsOf chipMetrics b.1 b.2.1
      let da := degClass ma.maxDeg
      let db := degClass mb.maxDeg
      if ta.rank != tb.rank then ta.rank < tb.rank
      else if da != db then da < db
      else if a.2.1 != b.2.1 then a.2.1 > b.2.1
      else if ra != rb then ra > rb
      else if ma.privLifted != mb.privLifted then ma.privLifted > mb.privLifted
      else a.1 < b.1
    let mut buckets : Array AutoGroupBucket := #[]
    for (nm, cols, calls, mem) in cands do
      let lk := calls + mem
      let cm := metricsOf chipMetrics nm cols
      let dc := degClass cm.maxDeg
      let (tier, rows) := chipAutoGroupTier profile hotChips nm
      let lim := limitsOf tier
      match buckets.findIdx? (fun b => b.accepts lim tier cols lk dc rows hasProfile cm) with
      | some i => buckets := buckets.modify i (·.push nm cols lk rows cm)
      | none => buckets := buckets.push (AutoGroupBucket.single nm tier cols lk dc rows cm)
    let mut groups := existing
    let mut grpIdx := 0
    let mut singleIdx := 0
    for b in buckets do
      if b.members.size ≥ 2 then
        groups := groups ++ [(s!"Prog::auto_{policy.name}_grp_{grpIdx}", b.members.toList)]
        grpIdx := grpIdx + 1
      else if b.members.size == 1 && b.minLk ≥ 2 &&
          b.shared + b.priv ≤ (135 * b.maxCols) / 100 + 16 then
        groups := groups ++ [(s!"Prog::auto_{policy.name}_c2_{singleIdx}", b.members.toList)]
        singleIdx := singleIdx + 1
    return groups

/-- One-line summary of a grouping plan before layout: circuit count (multi-member groups
plus standalone chips), estimated stage-1 columns (`1 + max(shared) + Σ privLifted` per group
plus raw width of standalone chips), widest estimated circuit, and largest group size.
Members are counted once, in plan order; entries never join groups. A report line; it
decides nothing (exact layouts are computed by `Aiur.Optimized.Grouping.compile`). -/
def autoGroupStatsLine (entries : List String) (chips : List (String × Nat × Nat × Nat))
    (groups : List (String × List String))
    (chipMetrics : Std.HashMap String ChipGroupMetrics := {}) : String := Id.run do
  let chipCols : Std.HashMap String Nat :=
    chips.foldl (init := {}) fun m (nm, cols, _, _) => m.insert nm cols
  let mut covered : Std.HashSet String := {}
  let mut multi := 0
  let mut groupedCols := 0
  let mut widest := 0
  let mut largest := 0
  for (_, ms) in groups do
    let present := (ms.filter fun nm =>
      chipCols.contains nm && !entries.contains nm && !covered.contains nm).eraseDups
    if present.length ≥ 2 then
      let shared := present.foldl (fun acc nm =>
        max acc (metricsOf chipMetrics nm (chipCols.getD nm 0)).shared) 0
      let priv := present.foldl (fun acc nm =>
        acc + (metricsOf chipMetrics nm (chipCols.getD nm 0)).privLifted) 0
      let w1 := 1 + shared + priv
      multi := multi + 1
      groupedCols := groupedCols + w1
      widest := max widest w1
      largest := max largest present.length
      for nm in present do covered := covered.insert nm
  let mut standalone := 0
  let mut standaloneCols := 0
  for (nm, cols, _, _) in chips do
    if !covered.contains nm then
      standalone := standalone + 1
      standaloneCols := standaloneCols + cols
      widest := max widest cols
  return s!"circuits {multi + standalone} ({multi} multi-member groups, {standalone} standalone \
    chips), estimated stage-1 columns {groupedCols + standaloneCols} (grouped {groupedCols}, \
    standalone {standaloneCols}), widest estimated circuit {widest}, largest group {largest} \
    members"

#guard AutoGroupPolicy.ofString? "conservative" == some .conservative
#guard AutoGroupPolicy.ofString? "balanced" == some .balanced
#guard AutoGroupPolicy.ofString? "shrink" == some .shrink
#guard AutoGroupPolicy.ofString? "unknown" == none
#guard autoGroupLibraryEligible "Blake3::hash_blocks" == true
#guard autoGroupLibraryEligible "KernelPrim::klimbs_add" == true
#guard autoGroupLibraryEligible "Blake3::compress" == false
#guard autoGroupLibraryEligible "StarkIO::read_byte_stream" == false
#guard autoGroupLibraryEligible "IxVMIO::read_claim" == false
#guard autoGroupLibraryEligible "KzgIO::read_proof" == false

#guard
  let chips : List (String × Nat × Nat × Nat) :=
    [ ("Prog::main0", 16, 1, 0)
    , ("Blake3::compress", 803, 417, 0)
    , ("StarkIO::read_byte_stream", 36, 7, 8)
    , ("Blake3::hash_blocks", 192, 8, 8)
    , ("Blake3::finish", 164, 9, 4)
    , ("Prog::f1", 40, 2, 0)
    , ("Prog::f2", 95, 3, 0)
    , ("Prog::f3", 120, 0, 0)
    , ("Prog::f4", 180, 10, 0) ]
  let entries := ["Prog::main0"]
  let gCons := buildAutoGroupsWithPolicy .conservative entries chips []
  let gBal := buildAutoGroupsWithPolicy .balanced entries chips []
  let gShr := buildAutoGroupsWithPolicy .shrink entries chips []
  let allMembers (gs : List (String × List String)) : List String := gs.flatMap Prod.snd
  let noForbidden (gs : List (String × List String)) : Bool :=
    let ms := allMembers gs
    !ms.contains "Prog::main0" && !ms.contains "Blake3::compress" &&
      !ms.contains "StarkIO::read_byte_stream"
  noForbidden gCons && noForbidden gBal && noForbidden gShr &&
    !(allMembers gCons).contains "Blake3::hash_blocks" &&
    (allMembers gBal).contains "Blake3::hash_blocks" &&
    (allMembers gShr).contains "Blake3::hash_blocks" &&
    (allMembers gShr).contains "Prog::f3" &&
    gShr.length == 1 && (allMembers gShr).length == 6

#guard
  let chips : List (String × Nat × Nat × Nat) :=
    [("Prog::a", 40, 2, 0), ("Prog::b", 40, 2, 0)]
  let metrics : Std.HashMap String ChipGroupMetrics :=
    ({} : Std.HashMap String ChipGroupMetrics)
      |>.insert "Prog::a" { maxDeg := 3, shared := 40 }
      |>.insert "Prog::b" { maxDeg := 5, shared := 40 }
  let gBal := buildAutoGroupsWithPolicy .balanced [] chips [] (chipMetrics := metrics)
  let gShr := buildAutoGroupsWithPolicy .shrink [] chips [] (chipMetrics := metrics)
  gBal.all (fun (_, ms) => ms.length < 2) && gShr.all (fun (_, ms) => ms.length < 2)

#guard
  let chips : List (String × Nat × Nat × Nat) :=
    [("Prog::w1", 500, 4, 0), ("Prog::w2", 500, 4, 0)]
  let metrics : Std.HashMap String ChipGroupMetrics :=
    ({} : Std.HashMap String ChipGroupMetrics)
      |>.insert "Prog::w1" { maxDeg := 3, shared := 200, privLifted := 275 }
      |>.insert "Prog::w2" { maxDeg := 3, shared := 200, privLifted := 275 }
  let gBal := buildAutoGroupsWithPolicy .balanced [] chips [] (chipMetrics := metrics)
  let gShr := buildAutoGroupsWithPolicy .shrink [] chips [] (chipMetrics := metrics)
  -- `estW1 = 200 + 275 + 275 = 750`: rejected by unprofiled `balanced` (`maxGroupEstW1 = 700`), accepted by `shrink` (`768`).
  gBal.all (fun (_, ms) => ms.length < 2) && gShr.any (fun (_, ms) => ms.length == 2)

#guard jpParentFunChip? "Prog::j7_34" == some "Prog::f7"
#guard jpParentFunChip? "Prog::j245_551" == some "Prog::f245"
#guard jpParentFunChip? "Prog::f7" == none
#guard jpParentFunChip? "Blake3::compress" == none
#guard isProgRuntimeHelper "Prog::check_u56" == true
#guard isProgRuntimeHelper "Prog::divmod_256_56" == true
#guard isProgRuntimeHelper "Prog::_ixvm_stream_to_D3" == true
#guard isProgRuntimeHelper "Prog::f7" == false
#guard isProgRuntimeHelper "Prog::j7_34" == false
#guard isProgRuntimeHelper "Prog::main0" == false
#guard isProgRuntimeHelper "Prog::_aggregation_range_inputs" == false

#guard
  let mkChip (nm : String) (cols : Nat) (callees : List String) : Aiur.Circuit.Chip F :=
    { name := nm, inputs := [], output := .field (.const 0), numVars := cols
      constraints := [], memory := []
      sends := callees.map fun dst =>
        { channel := dst, args := [], result := .field 0, enable := .const 1 } }
  let sysChips : List (Aiur.Circuit.Chip F) :=
    [ mkChip "Prog::f1" 20 ["Prog::f1", "Prog::f2"]
    , mkChip "Prog::f2" 30 []
    , mkChip "Prog::j2_0" 28 []
    , mkChip "Prog::check_u56" 9 []
    , mkChip "Prog::f50" 120 ["Prog::f50", "Prog::f99"]
    , mkChip "Prog::f99" 200 [] ]
  let hot := staticHotChipsOf sysChips
  hot.contains "Prog::f1" &&
    hot.contains "Prog::f2" &&
    hot.contains "Prog::j2_0" &&
    hot.contains "Prog::check_u56" &&
    !hot.contains "Prog::f50" &&
    !hot.contains "Prog::f99"

#guard
  let chips : List (String × Nat × Nat × Nat) :=
    [ ("Prog::hot1", 28, 2, 0)
    , ("Prog::hot2", 30, 2, 0)
    , ("Prog::cold1", 30, 2, 0)
    , ("Prog::cold2", 32, 2, 0) ]
  let hot : Std.HashSet String := ({} : Std.HashSet String) |>.insert "Prog::hot1" |>.insert "Prog::hot2"
  let gBal := buildAutoGroupsWithPolicy .balanced [] chips [] (hotChips := hot)
  let gShr := buildAutoGroupsWithPolicy .shrink [] chips [] (hotChips := hot)
  let balMembers := gBal.flatMap Prod.snd
  -- `.balanced` isolates hot chips and groups cold chips; `.shrink` groups hot with hot and cold with cold, never mixing.
  !balMembers.contains "Prog::hot1" && !balMembers.contains "Prog::hot2" &&
    balMembers.contains "Prog::cold1" && balMembers.contains "Prog::cold2" &&
    gShr.length == 2 &&
    gShr.all (fun (_, ms) =>
      (ms.all (hot.contains ·)) || (ms.all (!hot.contains ·)))

#guard
  match parseProfileRowsJson
      "{\"callables\":[{\"callable\":\"Prog::f3\",\"rows\":33230},{\"callable\":\"Prog::f9\",\"rows\":12}]}" with
  | .ok m => m.getD "Prog::f3" 0 == 33230 && m.getD "Prog::f9" 0 == 12 && m.getD "Prog::missing" 0 == 0
  | .error _ => false

#guard
  match parseProfileRowsJson
      "{\"circuits\":[{\"name\":\"Prog::f4\",\"real_rows\":48000}]}" with
  | .ok m => m.getD "Prog::f4" 0 == 48000
  | .error _ => false

#guard
  match parseProfileRowsJson "{\"Prog::f7\":4114}" with
  | .ok m => m.getD "Prog::f7" 0 == 4114
  | .error _ => false

#guard (parseProfileRowsJson "{}").isOk == false
#guard (parseProfileRowsJson "not json").isOk == false

#guard
  -- 3-tier profile-guided grouping: cold chips pack past narrow `w1Pct*max` up to `maxGroupEstW1`,
  -- warm chips pack separately, and hot chips are isolated under `balanced` or row-ratio-gated under `shrink`.
  let chips : List (String × Nat × Nat × Nat) :=
    [ ("Prog::c1", 50, 2, 0), ("Prog::c2", 50, 2, 0), ("Prog::c3", 50, 2, 0)
    , ("Prog::w1", 50, 2, 0), ("Prog::w2", 52, 2, 0)
    , ("Prog::h_fast", 30, 2, 0), ("Prog::h_mid1", 30, 2, 0), ("Prog::h_mid2", 31, 2, 0) ]
  let metrics : Std.HashMap String ChipGroupMetrics :=
    ({} : Std.HashMap String ChipGroupMetrics)
      |>.insert "Prog::c1" { maxDeg := 3, shared := 50, privLifted := 60 }
      |>.insert "Prog::c2" { maxDeg := 3, shared := 50, privLifted := 60 }
      |>.insert "Prog::c3" { maxDeg := 3, shared := 50, privLifted := 60 }
  let rowMap : Std.HashMap String Nat :=
    ({} : Std.HashMap String Nat)
      |>.insert "Prog::c1" 1 |>.insert "Prog::c2" 2 |>.insert "Prog::c3" 3
      |>.insert "Prog::w1" 100 |>.insert "Prog::w2" 120
      |>.insert "Prog::h_fast" 30000 |>.insert "Prog::h_mid1" 1000 |>.insert "Prog::h_mid2" 1200
  let prof : AutoGroupProfile := { rows? := some rowMap }
  let gBal := buildAutoGroupsWithPolicy .balanced [] chips [] (chipMetrics := metrics) (profile := prof)
  let gShr := buildAutoGroupsWithPolicy .shrink [] chips [] (chipMetrics := metrics) (profile := prof)
  let balHasAllCold := gBal.any fun (_, ms) =>
    ms.contains "Prog::c1" && ms.contains "Prog::c2" && ms.contains "Prog::c3" && ms.length == 3
  let balHasWarm := gBal.any fun (_, ms) =>
    ms.contains "Prog::w1" && ms.contains "Prog::w2" && ms.length == 2
  let balNoHot := (gBal.flatMap Prod.snd).all fun nm =>
    nm != "Prog::h_fast" && nm != "Prog::h_mid1" && nm != "Prog::h_mid2"
  let shrMidHotPaired := gShr.any fun (_, ms) =>
    ms.contains "Prog::h_mid1" && ms.contains "Prog::h_mid2" && !ms.contains "Prog::h_fast"
  balHasAllCold && balHasWarm && balNoHot && shrMidHotPaired

/-- Collect lowered `Prog` function names marked `FnSchedule.isStatic == true`
via `sched.byFun` / `sched.byAddress` for `PartialEval.PEConfig.staticFns`. -/
def resolveStaticFns (src : Src.Program) (P : Fir.Program)
    (resolvedSched : Schedule.CircuitSchedule) : List String :=
  P.funList.filterMap fun (fid, fd) =>
    let fs := resolvedSched.forFun fid (funAddress? src fd)
    if fs.isStatic then some (funName fid) else none

/-- Resolve `FnSchedule.intrinsic` (`"field.{add,sub,mul,neg,inv,div,is_zero,eq}"`)
directives from `resolvedSched` (`byFun` / `byAddress`) into concrete
`FieldLower.FieldBinding`s against the lowered `Prog` functions `fns`. -/
def resolveIntrinsicBindings (src : Src.Program) (P : Fir.Program)
    (resolvedSched : Schedule.CircuitSchedule) (fns : List Lower.Fn) :
    List FieldLower.FieldBinding :=
  P.funList.filterMap fun (fid, fd) => do
    let fs := resolvedSched.forFun fid (funAddress? src fd)
    let intrName ← fs.intrinsic
    let op ← FieldLower.FieldOp.ofIntrinsicName? intrName
    let nm := funName fid
    let fnDef ← fns.find? (·.name == nm)
    let dropFirstParam ← op.dropModulus? (FieldLower.allFieldParams fnDef) fnDef.params.length
    return { fnName := nm, op, dropFirstParam }

private def applyPostPrimOpts (src : Src.Program) (P : Fir.Program) (i : Nat)
    (resolvedSched : Schedule.CircuitSchedule)
    (lpPre : TypedLower.LoweredProgram)
    (inlineFuse : Bool := false)
    (partialEval : Bool := false)
    (fieldLower : Bool := false)
    (fieldTarget : FieldTarget := .goldilocks)
    (forcePrune : Bool := false)
    (partialEvalTargeted : Bool := false)
    (entryRoot? : Option String := none) (fastGoldilocksLimbs : Bool := false)
    (fastGoldilocksAdd : Bool := false) : TypedLower.LoweredProgram :=
  let entryRoot := entryRoot?.getD (entryName i)
  let lpPre := if fieldLower && (fastGoldilocksLimbs || fastGoldilocksAdd) && fieldTarget == .goldilocks then
    GoldilocksLimbMul.lowerProgram P
      (fun id fd => fastGoldilocksLimbs &&
        (resolvedSched.forFun id (funAddress? src fd)).intrinsic == some "field.mul") lpPre
      (fun id fd => fastGoldilocksAdd &&
        (resolvedSched.forFun id (funAddress? src fd)).intrinsic == some "field.add")
    else lpPre
  let lp0 : TypedLower.LoweredProgram :=
    if fieldLower then
      let explicit := resolveIntrinsicBindings src P resolvedSched lpPre.program.functions
      let flCfgPre : FieldLower.Config :=
        { ambientModulus := fieldTarget.modulus
          bindings := explicit
          pruneRoots := if inlineFuse || partialEval then none else some [entryRoot] }
      FieldLower.lowerProgram flCfgPre lpPre
    else
      lpPre
  let lp1 : TypedLower.LoweredProgram :=
    if inlineFuse then
      let optFns := InlineFuse.optimizeFns lp0.program.functions
      let pruned := InlineFuse.pruneUnreachable [entryRoot] optFns
      { lp0 with program := { lp0.program with functions := pruned } }
    else if forcePrune then
      let pruned := InlineFuse.pruneUnreachable [entryRoot] lp0.program.functions
      { lp0 with program := { lp0.program with functions := pruned } }
    else
      lp0
  let lp2 : TypedLower.LoweredProgram :=
    if partialEval then
      let staticFns := resolveStaticFns src P resolvedSched
      let peCfg : PartialEval.PEConfig :=
        if partialEvalTargeted then
          PartialEval.PEConfig.targeted staticFns PartialEval.defaultNoSpecFns true
        else
          { staticFns := staticFns
            noSpecFns := PartialEval.defaultNoSpecFns
            prune := true }
      let prog' := PartialEval.partialEvalProg peCfg [entryRoot] lp1.program
      let tier' := FieldLower.computeTier prog'.functions
      { lp1 with program := prog', tier := tier' }
    else
      lp1
  let lp3 : TypedLower.LoweredProgram :=
    if fieldLower && (inlineFuse || partialEval) then
      let explicit := resolveIntrinsicBindings src P resolvedSched lp2.program.functions
      let flCfgPost : FieldLower.Config :=
        { ambientModulus := fieldTarget.modulus
          bindings := explicit
          pruneRoots := some [entryRoot] }
      FieldLower.lowerProgram flCfgPost lp2
    else
      lp2
  lp3

/-- Apply optional typed-lowering passes (`CompressionIntrinsics`, `KernelPrimLink`,
`BytesPrimLink`, `CodecPrimLink`, `ContainerPrimLink`, `FieldLower`, `InlineFuse`,
`PartialEval`) in composable sequence on a `TypedLower.LoweredProgram`:
1. `CompressionIntrinsics` runs first so pure `ByteList` → `Bytes::Stream` elimination
   completes before downstream primitive linkers (`KernelPrimLink`, `BytesPrimLink`,
   `CodecPrimLink`, `ContainerPrimLink`) inspect signatures, followed by optional
   `FieldLower` before inlining can obscure function boundaries;
2. Optional `InlineFuse.optimizeFns` + `pruneUnreachable`;
3. Optional `PartialEval.partialEvalProg` (populating `PEConfig.staticFns` from
   `FnSchedule.isStatic == true`, defaulting to auto-specialization when empty,
   collapsing static VK DAGs / constant lists over native field ops);
4. When `fieldLower = true`, run a final `FieldLower.lowerProgram` cleanup pass
   to fold constants exposed by `PartialEval`, prune all dead helpers, and
   auto-downgrade `TableTier` to `.none` when zero byte/word helpers remain. -/
def applyTypedOpts (src : Src.Program) (P : Fir.Program) (i : Nat)
    (resolvedSched : Schedule.CircuitSchedule)
    (lowered0 : TypedLower.LoweredProgram)
    (inlineFuse : Bool := false)
    (partialEval : Bool := false)
    (fieldLower : Bool := false)
    (fieldTarget : FieldTarget := .goldilocks)
    (forcePrune : Bool := false)
    (compression : CompressionOptions := {})
    (partialEvalTargeted : Bool := false) : TypedLower.LoweredProgram :=
  let nonFieldBindings :=
    (CompressionIntrinsics.resolveCompressionBindings src P resolvedSched
      lowered0.program.functions lowered0.program.enums).filter
      fun b => match b.op with
        | .field _ => false
        | .goldilocks _ => compression.emulateGoldilocks || fieldTarget == .goldilocks
        | .blake3 _ => compression.linkBlake3
        | .witness _ => compression.witnessIO
  let lpComp : TypedLower.LoweredProgram :=
    if !nonFieldBindings.isEmpty then
      let cCfg : CompressionIntrinsics.CompressionConfig :=
        { bindings := nonFieldBindings
          enums := lowered0.program.enums
          enableField := false
          enableGoldilocks := compression.emulateGoldilocks || fieldTarget == .goldilocks
          enableBlake3 := compression.linkBlake3
          enableWitnessIO := compression.witnessIO
          inlineOps := true
          pruneRoots := none }
      CompressionIntrinsics.lowerCompressionProgram cCfg lowered0
    else
      lowered0
  let kpBinds := KernelPrimLink.resolveKernelPrimBindings src P resolvedSched
    lpComp.program.functions lpComp.program.enums
  let lpK : TypedLower.LoweredProgram :=
    if kpBinds.isEmpty then lpComp
    else KernelPrimLink.lowerKernelPrimProgram
      { bindings := kpBinds, enums := lpComp.program.enums } lpComp
  let bpBinds := BytesPrimLink.resolveBytesPrimBindings src P resolvedSched
    lpK.program.functions lpK.program.enums
  let lpB : TypedLower.LoweredProgram :=
    if bpBinds.isEmpty then lpK
    else BytesPrimLink.lowerBytesPrimProgram
      { bindings := bpBinds, inlineOps := true, enums := lpK.program.enums } lpK
  let codBinds := CodecPrimLink.resolveCodecPrimBindings src P resolvedSched
    lpB.program.functions lpB.program.enums (splitTagToU32 := true)
  let lpCod : TypedLower.LoweredProgram :=
    if codBinds.isEmpty then lpB
    else CodecPrimLink.lowerCodecPrimProgram
      { bindings := codBinds, enums := lpB.program.enums, splitTagToU32 := true, inlineOps := true } lpB
  let cpBinds := ContainerPrimLink.resolveContainerPrimBindings src P resolvedSched
    lpCod.program.functions lpCod.program.enums
  let lpC : TypedLower.LoweredProgram :=
    if cpBinds.isEmpty then lpCod
    else ContainerPrimLink.lowerContainerPrimProgram
      { bindings := cpBinds, inlineOps := true, enums := lpCod.program.enums } lpCod
  applyPostPrimOpts src P i resolvedSched lpC inlineFuse partialEval fieldLower fieldTarget forcePrune partialEvalTargeted
    none (compression.fastGoldilocksLimbs && !compression.emulateGoldilocks)
    (compression.fastGoldilocksAdd && !compression.emulateGoldilocks)

/-- Fail-closed validation and lowering of `CompressionIntrinsics`, `KernelPrimLink`,
`BytesPrimLink`, `CodecPrimLink`, and `ContainerPrimLink` in exact pass order (running
`CompressionIntrinsics` first so `ByteList` → `Bytes::Stream` elimination completes before
downstream primitive validators/linkers inspect signatures), followed by `applyPostPrimOpts`. -/
private def applyTypedOptsChecked (src : Src.Program) (P : Fir.Program) (i : Nat)
    (resolvedSched : Schedule.CircuitSchedule)
    (lowered0 : TypedLower.LoweredProgram)
    (inlineFuse : Bool := false)
    (partialEval : Bool := false)
    (fieldLower : Bool := false)
    (fieldTarget : FieldTarget := .goldilocks)
    (forcePrune : Bool := false)
    (compression : CompressionOptions := {})
    (diagTail : String := "")
    (partialEvalTargeted : Bool := false)
    (entryRoot? : Option String := none) : Except String TypedLower.LoweredProgram := do
  (CompressionIntrinsics.validateCompressionBindings src P resolvedSched
    lowered0.program.functions lowered0.program.enums
    (compression.emulateGoldilocks || fieldTarget == .goldilocks)
    compression.linkBlake3 compression.witnessIO).mapError (· ++ diagTail)
  let nonFieldBindings :=
    (CompressionIntrinsics.resolveCompressionBindings src P resolvedSched
      lowered0.program.functions lowered0.program.enums).filter
      fun b => match b.op with
        | .field _ => false
        | .goldilocks _ => compression.emulateGoldilocks || fieldTarget == .goldilocks
        | .blake3 _ => compression.linkBlake3
        | .witness _ => compression.witnessIO
  let lpComp : TypedLower.LoweredProgram :=
    if !nonFieldBindings.isEmpty then
      let cCfg : CompressionIntrinsics.CompressionConfig :=
        { bindings := nonFieldBindings
          enums := lowered0.program.enums
          enableField := false
          enableGoldilocks := compression.emulateGoldilocks || fieldTarget == .goldilocks
          enableBlake3 := compression.linkBlake3
          enableWitnessIO := compression.witnessIO
          inlineOps := true
          pruneRoots := none }
      CompressionIntrinsics.lowerCompressionProgram cCfg lowered0
    else
      lowered0
  (KernelPrimLink.validateKernelPrimBindings src P resolvedSched
    lpComp.program.functions lpComp.program.enums).mapError (· ++ diagTail)
  let kpBinds := KernelPrimLink.resolveKernelPrimBindings src P resolvedSched
    lpComp.program.functions lpComp.program.enums
  let lpK : TypedLower.LoweredProgram :=
    if kpBinds.isEmpty then lpComp
    else KernelPrimLink.lowerKernelPrimProgram
      { bindings := kpBinds, enums := lpComp.program.enums } lpComp
  (BytesPrimLink.validateBytesPrimBindings src P resolvedSched
    lpK.program.functions lpK.program.enums (allowPinnedSource := entryRoot?.isSome)).mapError (· ++ diagTail)
  let bpBinds := BytesPrimLink.resolveBytesPrimBindings src P resolvedSched
    lpK.program.functions lpK.program.enums
  let lpB : TypedLower.LoweredProgram :=
    if bpBinds.isEmpty then lpK
    else BytesPrimLink.lowerBytesPrimProgram
      { bindings := bpBinds, inlineOps := true, enums := lpK.program.enums } lpK
  (CodecPrimLink.validateCodecPrimBindings src P resolvedSched
    lpB.program.functions lpB.program.enums (splitTagToU32 := true)).mapError (· ++ diagTail)
  let codBinds := CodecPrimLink.resolveCodecPrimBindings src P resolvedSched
    lpB.program.functions lpB.program.enums (splitTagToU32 := true)
  let lpCod : TypedLower.LoweredProgram :=
    if codBinds.isEmpty then lpB
    else CodecPrimLink.lowerCodecPrimProgram
      { bindings := codBinds, enums := lpB.program.enums, splitTagToU32 := true, inlineOps := true } lpB
  (ContainerPrimLink.validateContainerPrimBindings src P resolvedSched
    lpCod.program.functions lpCod.program.enums).mapError (· ++ diagTail)
  let cpBinds := ContainerPrimLink.resolveContainerPrimBindings src P resolvedSched
    lpCod.program.functions lpCod.program.enums
  let lpC : TypedLower.LoweredProgram :=
    if cpBinds.isEmpty then lpCod
    else ContainerPrimLink.lowerContainerPrimProgram
      { bindings := cpBinds, inlineOps := true, enums := lpCod.program.enums } lpCod
  return applyPostPrimOpts src P i resolvedSched lpC
    inlineFuse partialEval fieldLower fieldTarget forcePrune partialEvalTargeted entryRoot?
    (compression.fastGoldilocksLimbs && !compression.emulateGoldilocks)
    (compression.fastGoldilocksAdd && !compression.emulateGoldilocks)

/-- Field-agnostic result of typed lowering and optimization passes (before field linking). -/
structure TypedLoweredResult where
  lowered : TypedLower.LoweredProgram
  shapeAccepted : Bool
  entry : String
  exportRep : TypedRep.Rep
  resolvedGroups : List (String × List String) := []
  aliasSpec? : Option CompressionIntrinsics.AliasSpec := none
  fuelErase : FuelErase.FuelEraseResult := default
  deadFieldsErased : Nat := 0
  deadJpsErased : Nat := 0
  splitFastpathArms : Nat := 0
  bigNatPlan : BigNatLower.BigNatPlan := .empty
  firWork : Fir.Program := default
  shapeDiag : String := ""
  paramsEntry? : Option (ParamsEntry.ParamsDesc × Fir.FunId) := none

mutual

private def tyHasPrefixD (pfx : String) : Lower.Ty → Bool
  | .named nm args => nm.startsWith pfx || tyListHasPrefixD pfx args
  | .tuple ts => tyListHasPrefixD pfx ts
  | .array t _ | .ptr t => tyHasPrefixD pfx t
  | _ => false

private def tyListHasPrefixD (pfx : String) : List Lower.Ty → Bool
  | [] => false
  | t :: ts => tyHasPrefixD pfx t || tyListHasPrefixD pfx ts

end

/-- True iff `prog`'s functions or enum declarations reference `KernelPrim::*` or `Lists::*`
(ensuring `Lists::List<UInt64::U64>` and `KernelPrim::*` stay linked even after function pruning). -/
def usesListsOrKernelPrim (prog : Aiur.Generic.Program Nat) : Bool :=
  KernelPrimLink.usesKernelPrimLibrary prog.functions ||
  prog.enums.any fun ed =>
    ed.constructors.any fun c =>
      c.fields.any fun t => tyHasPrefixD "Lists::" t || tyHasPrefixD "KernelPrim::" t

private def optTyListHasPrefixD (pfx : String) : Option (List Lower.Ty) → Bool
  | none => false
  | some ts => tyListHasPrefixD pfx ts

mutual

private def exprHasPrefixD (pfx : String) : Aiur.Generic.Expr Nat → Bool
  | .call nm targs xs =>
    nm.startsWith pfx || optTyListHasPrefixD pfx targs || exprListHasPrefixD pfx xs
  | .global nm _ => nm.startsWith pfx
  | .literal _ | .var _ | .control _ _ => false
  | .construct nm targs _ xs =>
    nm.startsWith pfx || optTyListHasPrefixD pfx targs || exprListHasPrefixD pfx xs
  | .constructAs _ ty _ xs => tyHasPrefixD pfx ty || exprListHasPrefixD pfx xs
  | .tuple xs | .array xs | .record _ xs | .update _ xs | .builtin _ xs =>
    exprListHasPrefixD pfx xs
  | .hint ty x _ => tyHasPrefixD pfx ty || exprHasPrefixD pfx x
  | .repeat x _ | .index x _ | .slice x _ _ | .member x _ | .project x _
  | .store x | .load x | .neg x => exprHasPrefixD pfx x
  | .letValue _ x b | .binary _ x b => exprHasPrefixD pfx x || exprHasPrefixD pfx b
  | .matchValue x arms => exprHasPrefixD pfx x || armsHasPrefixD pfx arms

private def exprListHasPrefixD (pfx : String) : List (Aiur.Generic.Expr Nat) → Bool
  | [] => false
  | x :: xs => exprHasPrefixD pfx x || exprListHasPrefixD pfx xs

private def armsHasPrefixD (pfx : String) :
    List (Aiur.Generic.Pattern Nat × Aiur.Generic.Expr Nat) → Bool
  | [] => false
  | (_, b) :: rest => exprHasPrefixD pfx b || armsHasPrefixD pfx rest

end

private def fnHasPrefixD (pfx : String) (f : Aiur.Generic.Function Nat) : Bool :=
  exprHasPrefixD pfx f.body ||
  tyHasPrefixD pfx f.result ||
  f.params.any fun p => tyHasPrefixD pfx p.2

private def enumsHavePrefixD (pfx : String) (enums : List Aiur.Generic.EnumDecl) : Bool :=
  enums.any fun ed =>
    ed.constructors.any fun c =>
      c.fields.any (tyHasPrefixD pfx)

private def progHasPrefixD (pfx : String) (prog : Aiur.Generic.Program Nat) : Bool :=
  prog.functions.any (fnHasPrefixD pfx) || enumsHavePrefixD pfx prog.enums

/-- Deduplicated demand-driven multi-field linker composing all referenced standard and
verified primitive modules (`U8Byte`, `UInt8`, `UInt32`, `UInt64`, `Options`, `Lists`,
`Fields`, `Bytes`, `Blake3`, `Goldilocks`, `StarkIO`, `KzgIO`, `IxVMIO`, `KernelPrim`,
`BytesPrim`, `IxCodec`, `ContainerPrim`) in topological dependency order, followed by
`Prog` and any custom `aliasSpec?.extraModule?`. -/
def linkedProgramWithAllPrimsNat (cfg : CompressionIntrinsics.LinkConfig)
    (lp : TypedLower.LoweredProgram) : Aiur.Modules.Program Nat :=
  let prog := match cfg.aliasSpec? with
    | some spec => spec.prog
    | none => lp.program
  let fns := prog.functions
  let needKernelPrim :=
    KernelPrimLink.usesKernelPrimLibrary fns || enumsHavePrefixD "KernelPrim::" prog.enums
  let needBytesPrim :=
    BytesPrimLink.usesBytesPrimLibrary fns || enumsHavePrefixD "BytesPrim::" prog.enums
  let needCodecPrim :=
    CodecPrimLink.usesCodecPrimLibrary fns || enumsHavePrefixD "IxCodec::" prog.enums
  let needContainerPrim :=
    ContainerPrimLink.usesContainerPrimLibrary fns || enumsHavePrefixD "ContainerPrim::" prog.enums
  let needBlake3 := cfg.linkBlake3 || needBytesPrim || CompressionIntrinsics.usesBlake3Library fns
  let needGoldilocks := cfg.emulateGoldilocks || CompressionIntrinsics.usesGoldilocksLibrary fns
  let needStarkIO := cfg.witnessIO || CompressionIntrinsics.usesStarkIOLibrary fns
  let needKzgIO := cfg.witnessIO || CompressionIntrinsics.usesKzgIOLibrary fns
  let needIxvmIO := cfg.witnessIO || needBytesPrim || CompressionIntrinsics.usesIxvmIOLibrary fns
  let needOptions := needContainerPrim || progHasPrefixD "Options::" prog
  let needBytes :=
    needBytesPrim || needCodecPrim || needContainerPrim || needKernelPrim || needBlake3 ||
    needStarkIO || needKzgIO || needIxvmIO || progHasPrefixD "Bytes::" prog
  let needLists :=
    needBytes || needBytesPrim || needCodecPrim || needContainerPrim || needKernelPrim || needBlake3 ||
    needStarkIO || needKzgIO || needIxvmIO || progHasPrefixD "Lists::" prog
  let needU64 :=
    lp.tier == .u64 || needKernelPrim || needBytesPrim || needBlake3 ||
    progHasPrefixD "UInt64::" prog
  let needU32 :=
    lp.tier == .u32 || needU64 || needKzgIO || needIxvmIO ||
    progHasPrefixD "UInt32::" prog
  let needU8 :=
    needU32 || needGoldilocks || needBytes || needCodecPrim || needStarkIO || needIxvmIO ||
    progHasPrefixD "UInt8::" prog
  let needU8Byte := lp.tier == .byte256
  let needFields := FieldLower.usesFieldsLibrary fns || needBlake3 || needGoldilocks
  let acc : Aiur.Modules.Program Nat := {}
  let acc := if needU8Byte then acc.append TypedLower.u8ByteModule else acc
  let acc := if needU8 then acc.append Aiur.Library.U8.source else acc
  let acc := if needU32 then acc.append Aiur.Library.U32.declarations else acc
  let acc := if needU64 then acc.append Aiur.Library.U64.declarations else acc
  let acc := if needOptions then acc.append Aiur.Library.Option.declarations else acc
  let acc := if needLists then acc.append Aiur.Library.List.declarations else acc
  let acc := if needFields then acc.append Aiur.Library.Field.declarations else acc
  let acc := if needBytes then acc.append Aiur.Library.Bytes.declarations else acc
  let acc := if needBlake3 then acc.append Aiur.Library.Blake3.declarations else acc
  let acc := if needGoldilocks then
    acc.append (if cfg.emulateGoldilocks then Aiur.Library.Field.Goldilocks.Emulated.declarations
                else Aiur.Library.Field.Goldilocks.declarations)
    else acc
  let acc := if needStarkIO then acc.append WitnessIO.starkIOModule else acc
  let acc := if needKzgIO then acc.append WitnessIO.kzgIOModule else acc
  let acc := if needIxvmIO then acc.append WitnessIO.ixvmIOModule else acc
  let acc := if needKernelPrim then acc.append KernelPrimSpec.kernelPrimModule else acc
  let acc := if needBytesPrim then acc.append BytesPrimSpec.bytesPrimModule else acc
  let acc := if needCodecPrim then acc.append CodecPrimSpec.codecPrimModule else acc
  let acc := if needContainerPrim then acc.append ContainerPrimSpec.containerPrimModule else acc
  let progMod : Aiur.Modules.Program Nat :=
    { modules := [{ name := moduleName, body := .definitions { program := prog } }] }
  let acc := acc.append progMod
  match cfg.aliasSpec?.bind (·.extraModule?) with
  | some extraMod => acc.append { modules := [extraMod] }
  | none => acc

/-- Specialize `linkedProgramWithAllPrimsNat` over any prime field `F`. -/
def linkedProgramWithAllPrims (F : Type) [NatCast F] (cfg : CompressionIntrinsics.LinkConfig)
    (lp : TypedLower.LoweredProgram) : Aiur.Modules.Program F :=
  (linkedProgramWithAllPrimsNat cfg lp).toField F

/-- Computable world check composing `KernelPrimLink.checkKernelPrimLinkedWorld` with
demand-gated `BytesPrimSpec.checkBytesPrimWorld`, `CodecPrimSpec.checkCodecPrimWorld`, and
`ContainerPrimSpec.checkContainerPrimWorld`. -/
def checkAllPrimsLinkedWorld {F : Type} [Field F] [DecidableEq F]
    (s : Aiur.Generic.Source F) (lp : TypedLower.LoweredProgram)
    (aliasSpec? : Option CompressionIntrinsics.AliasSpec := none) : Bool :=
  KernelPrimLink.checkKernelPrimLinkedWorld s lp aliasSpec? &&
  (!BytesPrimLink.usesBytesPrimLibrary lp.program.functions ||
    BytesPrimSpec.checkBytesPrimWorld s) &&
  (!CodecPrimLink.usesCodecPrimLibrary lp.program.functions ||
    CodecPrimSpec.checkCodecPrimWorld s) &&
  (!ContainerPrimLink.usesContainerPrimLibrary lp.program.functions ||
    ContainerPrimSpec.checkContainerPrimWorld s)

private def argHasLargeLit : Fir.Arg → Bool
  | .lit (.nat n) => decide (n ≥ natLimit)
  | _ => false

private def rhsHasLargeLit : Fir.Rhs → Bool
  | .arg a => argHasLargeLit a
  | .ctor _ as | .prim _ as | .call _ as => as.any argHasLargeLit
  | .proj _ _ _ => false

private def fmtArgShape (fsh : Fir.Shape.FunShapes) : Fir.Arg → String
  | .var v => s!"v{v}:{reprStr (fsh.var v)}"
  | .lit (.nat n) => s!"nat({n})"
  | .lit (.str s) => s!"str({s.length})"
  | .erased => "□"

private def fmtRhsBrief (P : Fir.Program) (cert : Fir.Shape.ShapeCert)
    (fsh : Fir.Shape.FunShapes) : Fir.Rhs → String
  | .arg a => s!"arg({fmtArgShape fsh a})"
  | .ctor c as => s!"ctor({reprStr c.key}, [{", ".intercalate (as.map (fmtArgShape fsh))}])"
  | .prim op as => s!"prim({op.name}, [{", ".intercalate (as.map (fmtArgShape fsh))}])"
  | .call g as =>
    let gTag := match P.fun? g with
      | some gdg => s!"f{g}:{reprStr gdg.key},p={reprStr (cert.fn g).params}"
      | none => s!"f{g}"
    s!"call({gTag}, [{", ".intercalate (as.map (fmtArgShape fsh))}])"
  | .proj v c i => s!"proj(v{v}:{reprStr (fsh.var v)}, {reprStr c}, {i})"

mutual
private def findLargeLitCode (P : Fir.Program) (cert : Fir.Shape.ShapeCert)
    (fsh : Fir.Shape.FunShapes) : Fir.Code → List String
  | .bind x r k =>
    let here := if rhsHasLargeLit r then
      [s!"bind v{x}:{reprStr (fsh.var x)} := {fmtRhsBrief P cert fsh r}"] else []
    here ++ findLargeLitCode P cert fsh k
  | .jp _ _ _ b k => findLargeLitCode P cert fsh b ++ findLargeLitCode P cert fsh k
  | .jmp j as =>
    if as.any argHasLargeLit then [s!"jmp j{j}([{", ".intercalate (as.map (fmtArgShape fsh))}])"] else []
  | .case _ alts d => findLargeLitAlts P cert fsh alts ++ findLargeLitOpt P cert fsh d
  | .ret a =>
    if argHasLargeLit a then [s!"ret({fmtArgShape fsh a}, fnRet={reprStr fsh.ret})"] else []
  | .tcall g as =>
    if as.any argHasLargeLit then
      let gTag := match P.fun? g with
        | some gdg => s!"f{g}:{reprStr gdg.key},p={reprStr (cert.fn g).params}"
        | none => s!"f{g}"
      [s!"tcall {gTag}([{", ".intercalate (as.map (fmtArgShape fsh))}])"]
    else []
  | .trap => []

private def findLargeLitAlts (P : Fir.Program) (cert : Fir.Shape.ShapeCert)
    (fsh : Fir.Shape.FunShapes) : List Fir.Alt → List String
  | [] => []
  | .mk _ b :: rest => findLargeLitCode P cert fsh b ++ findLargeLitAlts P cert fsh rest

private def findLargeLitOpt (P : Fir.Program) (cert : Fir.Shape.ShapeCert)
    (fsh : Fir.Shape.FunShapes) : Option Fir.Code → List String
  | none => []
  | some c => findLargeLitCode P cert fsh c
end

mutual
private def dumpBindsCode (P : Fir.Program) (cert : Fir.Shape.ShapeCert)
    (fsh : Fir.Shape.FunShapes) : Fir.Code → List String
  | .bind x r k =>
    s!"v{x}:{reprStr (fsh.var x)}:={fmtRhsBrief P cert fsh r}" :: dumpBindsCode P cert fsh k
  | .jp j _ _ b k =>
    (s!"jp{j}" :: dumpBindsCode P cert fsh b) ++ dumpBindsCode P cert fsh k
  | .case x alts d =>
    (s!"case(v{x}:{reprStr (fsh.var x)})" :: dumpBindsAlts P cert fsh alts) ++ dumpBindsOpt P cert fsh d
  | .jmp j as => [s!"jmp{j}({as.length})"]
  | .ret a => [s!"ret({fmtArgShape fsh a})"]
  | .tcall g as => [s!"tcall(f{g},{as.length})"]
  | .trap => ["trap"]

private def dumpBindsAlts (P : Fir.Program) (cert : Fir.Shape.ShapeCert)
    (fsh : Fir.Shape.FunShapes) : List Fir.Alt → List String
  | [] => []
  | .mk _ b :: rest => dumpBindsCode P cert fsh b ++ dumpBindsAlts P cert fsh rest

private def dumpBindsOpt (P : Fir.Program) (cert : Fir.Shape.ShapeCert)
    (fsh : Fir.Shape.FunShapes) : Option Fir.Code → List String
  | none => []
  | some c => dumpBindsCode P cert fsh c
end

mutual
private def firCodeCallsFun (target : Fir.FunId) : Fir.Code → Bool
  | .bind _ (.call g _) k => g == target || firCodeCallsFun target k
  | .bind _ _ k => firCodeCallsFun target k
  | .jp _ _ _ b k => firCodeCallsFun target b || firCodeCallsFun target k
  | .case _ alts d => firAltsCallFun target alts || firOptCallsFun target d
  | .tcall g _ => g == target
  | .jmp _ _ | .ret _ | .trap => false

private def firAltsCallFun (target : Fir.FunId) : List Fir.Alt → Bool
  | [] => false
  | .mk _ b :: rest => firCodeCallsFun target b || firAltsCallFun target rest

private def firOptCallsFun (target : Fir.FunId) : Option Fir.Code → Bool
  | none => false
  | some c => firCodeCallsFun target c
end

private def diagnoseLargeLit (src : Src.Program) (P : Fir.Program) (cert : Fir.Shape.ShapeCert)
    (shapeAcc0 foldedOk : Bool) (err : String) : String :=
  if (err.splitOn "≥ 2^").length ≤ 1 then ""
  else
    let wordOps : List (String × Bool) := (List.range src.size).filterMap fun c =>
      match Src.Pinned.wordAt? src.known.pins (src.addr c) with
      | some (w, op) =>
        if op.isPrimitive then
          let ok := match src.table.resolveOf c with | some (.word ..) => true | _ => false
          some (op.leanName w, ok)
        else none
      | none => none
    let wordW := (wordOps.filter (·.2)).map (·.1)
    let wordBody := (wordOps.filter (!·.2)).map (·.1)
    let w64Ctor := (src.known.wordCtors.lookup .w64).isSome
    let bvFin := src.known.bitVecOfFin.isSome
    let finMk := src.known.finMk.isSome
    let (hits, firstDump) : List String × String := P.funList.foldl (init := ([], "")) fun (acc, dump) (fid, fd) =>
      if acc.length ≥ 12 then (acc, dump)
      else
        let fsh := cert.fn fid
        let fs := findLargeLitCode P cert fsh fd.body
        if fs.isEmpty then (acc, dump)
        else
          let tag := s!"f{fid}({reprStr fd.key})"
          let dump' := if dump.isEmpty then
            let bs := (dumpBindsCode P cert fsh fd.body).take 35
            let callers := (P.funList.filterMap fun (cfid, cfd) =>
              if firCodeCallsFun fid cfd.body then some s!"f{cfid}({reprStr cfd.key})" else none).take 6
            s!" firstFn={tag}(params={reprStr fsh.params},ret={reprStr fsh.ret},callers=[{",".intercalate callers}]): [{" | ".intercalate bs}]"
          else dump
          (acc ++ (fs.take (12 - acc.length)).map fun s => s!"{tag}: {s}", dump')
    s!" [large-lit-diag: shapeAcc0={shapeAcc0} foldedOk={foldedOk} wordW={wordW.length}[{",".intercalate (wordW.take 20)}] wordBody={wordBody.length}[{",".intercalate (wordBody.take 20)}] unbox64=({w64Ctor},{bvFin},{finMk}) hits={hits.length}: {"; ".intercalate hits}{firstDump}]"

private def protectedIntrinsicFuns (resolvedSched : Schedule.CircuitSchedule) :
    Std.HashSet Fir.FunId :=
  resolvedSched.byFun.foldl (init := {}) fun s (fid, fs) =>
    if fs.intrinsic.isSome then s.insert fid else s

private def protectedPolyFuns (src : Src.Program) (P : Fir.Program)
    (resolvedSched : Schedule.CircuitSchedule) : Std.HashSet Fir.FunId := Id.run do
  let mut s : Std.HashSet Fir.FunId := {}
  for fid in P.exports do
    s := s.insert fid
  for (fid, fs) in resolvedSched.byFun do
    if let some nm := fs.intrinsic then
      if (ContainerPrimLink.ContainerPrimOp.ofIntrinsicName? nm).isNone then
        s := s.insert fid
  for (fFid, cFid) in GuessLower.guessFunPairs src P do
    s := (s.insert fFid).insert cFid
  return s

/-- Propagate per-function schedule entries (`byFun`) and groups from original
`FunId`s to clones created by `PolyFunSpecialize` via `origOf`. -/
private def propagateScheduleToClones (PBase : Fir.Program) (origOf : Array Fir.FunId)
    (resolvedSched : Schedule.CircuitSchedule) : Schedule.CircuitSchedule := Id.run do
  let mut byFunMap : Std.HashMap Fir.FunId Schedule.FnSchedule := {}
  for (fid, fs) in resolvedSched.byFun do
    byFunMap := byFunMap.insert fid fs
  let mut extraByFun : List (Fir.FunId × Schedule.FnSchedule) := []
  for cfid in [0:origOf.size] do
    if let some origFid := origOf[cfid]? then
      if cfid != origFid then
        if let some fs := byFunMap[origFid]? then
          let keepIntr := match fs.intrinsic with
            | some nm => (ContainerPrimLink.ContainerPrimOp.ofIntrinsicName? nm).isSome
            | none => false
          extraByFun := (cfid, { fs with intrinsic := if keepIntr then fs.intrinsic else none }) :: extraByFun
  if extraByFun.isEmpty then
    return resolvedSched
  let sched1 : Schedule.CircuitSchedule :=
    { resolvedSched with byFun := resolvedSched.byFun ++ extraByFun.reverse }
  let mut groups := sched1.groups
  for (cfid, fsClone) in extraByFun.reverse do
    if let some grp := fsClone.group then
      if let some fd := PBase.fun? cfid then
        if !TypedRep.shouldInlineFun PBase sched1 cfid fd then
          groups := addToGroup groups grp (qualified (funName cfid))
  return { sched1 with groups }

private def ctorRelevantFieldDoms : Nat → Src.Term → List Src.Term
  | k + 1, .pi _ _ cod => ctorRelevantFieldDoms k cod
  | 0, .pi b dom cod =>
    if b.rel.alwaysIrr then ctorRelevantFieldDoms 0 cod
    else dom :: ctorRelevantFieldDoms 0 cod
  | _, _ => []

private def ctorFieldIsNatInSrc (src : Src.Program) (ctorCid : Src.CId)
    (firArity fieldIdx : Nat) : Bool :=
  match src.known.nat, src.decl? ctorCid with
  | some natCid, some (.ctor _ _ _ _ params _ type) =>
    let doms := ctorRelevantFieldDoms params type
    if doms.length == firArity then
      match doms[fieldIdx]? with
      | some (.const cid _) => cid == natCid
      | _ => false
    else false
  | _, _ => false

private def collectConstructedSrcCtorsCode : Fir.Code → Std.HashSet Src.CId → Std.HashSet Src.CId
  | .bind _ (.ctor ci _) k, acc =>
    let acc1 := match ci.key with
      | .src cid => acc.insert cid
      | _ => acc
    collectConstructedSrcCtorsCode k acc1
  | .bind _ _ k, acc => collectConstructedSrcCtorsCode k acc
  | .jp _ _ _ b k, acc => collectConstructedSrcCtorsCode k (collectConstructedSrcCtorsCode b acc)
  | .case _ alts d, acc =>
    let acc1 := collectAlts alts acc
    match d with | some dc => collectConstructedSrcCtorsCode dc acc1 | none => acc1
  | .jmp _ _, acc | .ret _, acc | .tcall _ _, acc | .trap, acc => acc
where
  collectAlts : List Fir.Alt → Std.HashSet Src.CId → Std.HashSet Src.CId
    | [], acc => acc
    | .mk _ b :: rest, acc => collectAlts rest (collectConstructedSrcCtorsCode b acc)

private structure FunNatDefs where
  varBinds : Src.NatMap (List Fir.Rhs) := .leaf
  jpParams : Src.NatMap (List (List Fir.Var)) := .leaf
  jmpArgs : Src.NatMap (List (List Fir.Arg)) := .leaf
  retArgs : List Fir.Arg := []
  tcalls : List Fir.FunId := []

private def collectFunNatDefsCode : Fir.Code → FunNatDefs → FunNatDefs
  | .bind z rhs k, acc =>
    let prev := acc.varBinds.getD z []
    collectFunNatDefsCode k { acc with varBinds := acc.varBinds.insert z (rhs :: prev) }
  | .jp j ps _ b k, acc =>
    let prev := acc.jpParams.getD j []
    let acc1 := { acc with jpParams := acc.jpParams.insert j (ps :: prev) }
    collectFunNatDefsCode k (collectFunNatDefsCode b acc1)
  | .jmp j args, acc =>
    let prev := acc.jmpArgs.getD j []
    { acc with jmpArgs := acc.jmpArgs.insert j (args :: prev) }
  | .case _ alts d, acc =>
    let acc1 := collectAlts alts acc
    match d with | some dc => collectFunNatDefsCode dc acc1 | none => acc1
  | .ret a, acc => { acc with retArgs := a :: acc.retArgs }
  | .tcall g _, acc => { acc with tcalls := g :: acc.tcalls }
  | .trap, acc => acc
where
  collectAlts : List Fir.Alt → FunNatDefs → FunNatDefs
    | [], acc => acc
    | .mk _ b :: rest, acc => collectAlts rest (collectFunNatDefsCode b acc)

private def rhsIsNatVal (P : Fir.Program) (cert : Fir.Shape.ShapeCert)
    (fsh : Fir.Shape.FunShapes) : Fir.Rhs → Bool
  | .arg a => PtrEqReflect.isNatValShape (Fir.Shape.argShape fsh a)
  | .proj x ck i =>
    match Fir.Shape.projShape P cert fsh x ck i with
    | some σ => PtrEqReflect.isNatValShape σ
    | none => false
  | .prim op args =>
    match op with
    | .arr _ => false
    | _ => PtrEqReflect.isNatValShape (Fir.Shape.primShape op (args.map (Fir.Shape.argShape fsh)))
  | .call g _ => PtrEqReflect.isNatValShape (cert.fn g).ret
  | .ctor _ _ => false

private def refineFunLocalNatShapes (P : Fir.Program) (cert : Fir.Shape.ShapeCert)
    (fid : Fir.FunId) (fd : Fir.Fun) (defs : FunNatDefs) : Fir.Shape.FunShapes × Bool := Id.run do
  let fsh0 := cert.fn fid
  let mut paramSet : Std.HashSet Fir.Var := {}
  for p in fd.params do
    paramSet := paramSet.insert p.1
  let mut jpParamCount : Src.NatMap Nat := .leaf
  for (_, pss) in defs.jpParams.toList do
    for ps in pss do
      for p in ps do
        jpParamCount := jpParamCount.insert p (jpParamCount.getD p 0 + 1)
  let mut fsh := fsh0
  let mut anyChanged := false
  for _ in [0:12] do
    let mut stepChanged := false
    for (z, rhss) in defs.varBinds.toList do
      if fsh.var z == .any && !paramSet.contains z && jpParamCount.getD z 0 == 0 && !rhss.isEmpty then
        if rhss.all (rhsIsNatVal P cert fsh) then
          fsh := { fsh with vars := fsh.vars.insert z .nat }
          stepChanged := true
          anyChanged := true
    for (j, pss) in defs.jpParams.toList do
      match pss with
      | [ps] =>
        let argss := defs.jmpArgs.getD j []
        let curJoin := fsh.join j
        if !argss.isEmpty && curJoin.length == ps.length then
          let mut nextJoin := curJoin.toArray
          let mut joinChanged := false
          for (p, idx) in ps.zipIdx do
            if nextJoin[idx]? == some .any && fsh.var p == .any &&
                !paramSet.contains p && (defs.varBinds.get? p).isNone &&
                jpParamCount.getD p 0 == 1 then
              let allNat := argss.all fun args =>
                match args[idx]? with
                | some a => PtrEqReflect.isNatValShape (Fir.Shape.argShape fsh a)
                | none => false
              if allNat then
                nextJoin := nextJoin.setIfInBounds idx .nat
                fsh := { fsh with vars := fsh.vars.insert p .nat }
                joinChanged := true
          if joinChanged then
            fsh := { fsh with joins := fsh.joins.insert j nextJoin.toList }
            stepChanged := true
            anyChanged := true
      | _ => pure ()
    if !stepChanged then
      break
  if !anyChanged then
    return (fsh0, false)
  let certTest : Fir.Shape.ShapeCert := { cert with funs := cert.funs.insert fid fsh }
  if Fir.Shape.funOk P certTest fid fd then
    return (fsh, true)
  else
    return (fsh0, false)

/-- Refine `Shape.any` fields of unconstructed `Src` constructors (such as `Derived.pack`
in pattern matches) to `Shape.nat` when their `Src` declaration type is `Nat`, then
propagate `.nat` to local projections, aliases, join-point parameters, and return shapes.
Fail-closed gated by `Fir.Shape.check P cert'` (zero TCB expansion). -/
def refineUnseenNatFields (src : Src.Program) (P : Fir.Program)
    (cert : Fir.Shape.ShapeCert) : Fir.Shape.ShapeCert × Nat := Id.run do
  let mut constructed : Std.HashSet Src.CId := {}
  for ((_, fd) : Fir.FunId × Fir.Fun) in P.funList do
    constructed := collectConstructedSrcCtorsCode fd.body constructed
  let mut refinedFields := 0
  let mut datas' : Array (IxCC.Shape.DataDecl Key.CtorKey) := #[]
  for D in cert.datas do
    let mut ctors' : Array (Key.CtorKey × List IxCC.Shape.Shape) := #[]
    for (ck, fl) in D.ctors do
      match ck with
      | .src ctorCid =>
        if !constructed.contains ctorCid then
          let fl' := fl.zipIdx.map fun ((sh, idx) : IxCC.Shape.Shape × Nat) =>
            if sh == .any && ctorFieldIsNatInSrc src ctorCid fl.length idx then .nat else sh
          let delta := (fl.zip fl').foldl
            (fun (n : Nat) (p : IxCC.Shape.Shape × IxCC.Shape.Shape) => if p.1 != p.2 then n + 1 else n) 0
          refinedFields := refinedFields + delta
          ctors' := ctors'.push (ck, fl')
        else
          ctors' := ctors'.push (ck, fl)
      | _ =>
        ctors' := ctors'.push (ck, fl)
    datas' := datas'.push { D with ctors := ctors'.toList }
  if refinedFields == 0 then
    return (cert, 0)
  let cert1 : Fir.Shape.ShapeCert := { cert with datas := datas'.toList }
  if !Fir.Shape.check P cert1 then
    return (cert, 0)
  let defsByFun : List (Fir.FunId × Fir.Fun × FunNatDefs) :=
    P.funList.map fun ((fid, fd) : Fir.FunId × Fir.Fun) =>
      (fid, fd, collectFunNatDefsCode fd.body {})
  let mut funs2 := cert1.funs
  for (fid, fd, defs) in defsByFun do
    let (fsh', changed) := refineFunLocalNatShapes P cert1 fid fd defs
    if changed then
      funs2 := funs2.insert fid fsh'
  let cert2 : Fir.Shape.ShapeCert := { cert1 with funs := funs2 }
  let cert2 := if Fir.Shape.check P cert2 then cert2 else cert1
  let mut certCur := cert2
  for _ in [0:4] do
    let mut funsNext := certCur.funs
    let mut retChanged := false
    for (fid, _, defs) in defsByFun do
      let fsh := certCur.fn fid
      if fsh.ret == .any && (!defs.retArgs.isEmpty || !defs.tcalls.isEmpty) then
        let retsOk := defs.retArgs.all fun a =>
          PtrEqReflect.isNatValShape (Fir.Shape.argShape fsh a)
        let tcallsOk := defs.tcalls.all fun g =>
          PtrEqReflect.isNatValShape (certCur.fn g).ret
        if retsOk && tcallsOk then
          funsNext := funsNext.insert fid { fsh with ret := .nat }
          retChanged := true
    if !retChanged then
      break
    let certRet : Fir.Shape.ShapeCert := { certCur with funs := funsNext }
    if !Fir.Shape.check P certRet then
      break
    let mut funsProp := certRet.funs
    for (fid, fd, defs) in defsByFun do
      let (fsh', changed) := refineFunLocalNatShapes P certRet fid fd defs
      if changed then
        funsProp := funsProp.insert fid fsh'
    let certProp : Fir.Shape.ShapeCert := { certRet with funs := funsProp }
    if Fir.Shape.check P certProp then
      certCur := certProp
    else
      certCur := certRet
  if Fir.Shape.check P certCur then
    return (certCur, refinedFields)
  else
    return (cert, 0)

/-- Infer & check `Fir.Shape.ShapeCert`, resolve `Schedule.byAddress`, optionally run
certified `FuelErase` and `DeadFieldErase`, lower with `TypedLower`, and apply optional
`InlineFuse`, `PartialEval`, `FieldLower`, and `CompressionIntrinsics` / `aliasEntry`. -/
def lowerTyped (src : Src.Program) (P : Fir.Program) (i : Nat)
    (sched : Schedule.CircuitSchedule := {})
    (inlineFuse : Bool := false)
    (partialEval : Bool := false)
    (fieldLower : Bool := false)
    (fieldTarget : FieldTarget := .goldilocks)
    (compression : CompressionOptions := {})
    (fuelErase : Bool := true)
    (fuelEraseMin : Nat := FuelErase.depthRowBound)
    (deadFieldErase : Bool := true)
    (constFold : Bool := true)
    (partialEvalTargeted : Bool := false)
    (paramsNames? : Option (Std.HashMap String Ixon.Address) := none)
    (recursiveNames? : Option (Std.HashMap String Ixon.Address) := none)
    (rangeNames? : Option (Std.HashMap String Ixon.Address) := none)
    (aggrEntry : AggrStreamABI.Entry := .rangeLeaf) : Except String TypedLoweredResult := do
  let resolvedSched := resolveSchedule src P sched
  let feRes : FuelErase.FuelEraseResult :=
    if fuelErase then FuelErase.runFuelErase src P resolvedSched fuelEraseMin false
    else { program := P, plan := .leaf, erasedCount := 0, peelCount := 0, passCount := 0, exact2Pow39 := true }
  let (PDead, deadFieldsErased) :=
    if deadFieldErase then
      DeadFieldErase.runDeadFieldErase feRes.program (protectedIntrinsicFuns resolvedSched)
    else (feRes.program, 0)
  let (PPoly, origOf, polyClones) :=
    PolyFunSpecialize.runPolyFunSpecialize PDead (TypedRep.shapeInferConfig src)
      (protectedPolyFuns src PDead resolvedSched)
      (isPolyInd := PolyShapeInfer.isPolyIndOfSrc src)
      (srcSelfRecFields := PolyShapeInfer.ctorSelfRecFieldsOfSrc src)
      (isPolyFun := PolyFunSpecialize.isPolyFunOfSrc src)
  let resolvedSched := propagateScheduleToClones PPoly origOf resolvedSched
  let (PBase0, splitFastpathArms) := SplitFastpath.runSplitFastpath PPoly resolvedSched
  let (PBase, deadJpsErased) := DeadJpErase.eraseProgram PBase0
  let (cert0, shapeAccepted0, shapeDiag) ← match paramsNames?, recursiveNames?, rangeNames? with
    | none, none, none => pure (TypedRep.inferCheckedShapesWithDiag src PBase)
    | none, none, some names => do
      let some root := PBase.exports[i]? | throw s!"aggregation range entry export {i} is missing"
      let (cert, diag) ← AggrStreamABI.inferWithNames aggrEntry names src PBase root
      pure (cert, true, diag)
    | none, some names, none => do
      let some root := PBase.exports[i]? | throw s!"recursive entry export {i} is missing"
      let (cert, diag) ← RecursiveEntry.inferWithNames names src PBase root
      pure (cert, true, diag)
    | some names, none, none => do
      let some root := PBase.exports[i]? | throw s!"params-entry: missing export {i}"
      let (cert, diag) ← ParamsEntryShape.inferWithNames names src PBase root
      pure (cert, true, diag)
    | _, _, _ => throw "choose one structured entry ABI"
  let (cert, _) := if shapeAccepted0 then refineUnseenNatFields src PBase cert0 else (cert0, 0)
  let (PWork, shapeAccepted, foldedOk) :=
    if constFold then
      let folded := GuessLower.foldWord64 (GuessLower.foldOversizedNatCmp PBase cert) cert
      let ok := shapeAccepted0 && Fir.Shape.check folded cert
      if ok then (folded, true, true) else (PBase, shapeAccepted0, false)
    else
      (PBase, shapeAccepted0, false)
  let structured := paramsNames?.isSome || recursiveNames?.isSome || rangeNames?.isSome
  let PWorkLower := if structured then { PWork with exports := [] } else PWork
  let paramsEntry? ← match paramsNames? with
    | none => pure none
    | some _ => do
      let some root := PWork.exports[i]? | throw s!"params-entry: missing export {i}"
      let desc ← ParamsEntryShape.descriptor PWorkLower cert root
      pure (some (desc, root))
  let shapeDiag :=
    if deadJpsErased > 0 then s!"{shapeDiag}; dead-jp-erase: erased {deadJpsErased}" else shapeDiag
  let shapeDiag := match paramsEntry? with
    | none => shapeDiag
    | some (desc, root) =>
      s!"{shapeDiag}; checked f{root} params=D{desc.params.dataId}, digest=D{desc.digest.dataId}, bytes=D{desc.bytes.dataId}"
  let (lowered0, bigNatPlan) ← (BigNatLower.lowerProgramWithBigNat PWorkLower cert resolvedSched fieldLower).mapError fun e =>
    e ++ diagnoseLargeLit src PWork cert shapeAccepted0 foldedOk e
  BigNatWholeProof.requireFragment compression.bigNatProofFragment PWorkLower cert bigNatPlan
  let diagTail :=
    s!" [fuel-erase: erased={feRes.erasedCount}(peel={feRes.peelCount},pass={feRes.passCount}) {feRes.diag}; " ++
    s!"poly-clones={polyClones}; poly-shape: {shapeDiag}; big-nat: vars={bigNatPlan.bigVars.size},rets={bigNatPlan.bigRets.size},fields={bigNatPlan.bigDataFields.size}]"
  let optimized ← applyTypedOptsChecked src PWork i resolvedSched lowered0
    inlineFuse partialEval fieldLower fieldTarget false compression diagTail partialEvalTargeted
    (if structured then PWork.exports[i]?.map funName else none)
  let lowered ← match paramsEntry? with
    | none =>
      if recursiveNames?.isSome then do
        let program ← RecursiveEntry.attach optimized.program PWork i
        pure { optimized with program }
      else if rangeNames?.isSome then do
        let program ← AggrStreamABI.attach aggrEntry optimized.program PWork i
        pure { optimized with program }
      else pure optimized
    | some (desc, root) => ParamsEntryShape.install PWorkLower cert resolvedSched optimized desc i root
  if rangeNames?.isSome then
    if let some name := compression.entryName then
      unless aggrEntry.aliasAllowed name do
        throw "a specialized aggregation step cannot use another aggregation entry's reserved name"
  let entryName? := if rangeNames?.isSome then
    compression.entryName.orElse (fun _ => some aggrEntry.publicName)
    else compression.entryName
  let aliasSpec ← CompressionIntrinsics.aliasEntry lowered.program i
    entryName? (!structured && compression.assertOk)
  let entry := aliasSpec.entry
  let aliasSpec? := if aliasSpec.hasWrapper then some aliasSpec else none
  let exportRep := if structured then .irr else lowered.exportReps[i]?.getD .obj
  let resolvedGroups := propagateGroupsToLiftedJps src PWork resolvedSched lowered.program.functions
  return {
    lowered, shapeAccepted, entry, exportRep, resolvedGroups, aliasSpec?
    fuelErase := feRes, deadFieldsErased, deadJpsErased, splitFastpathArms, bigNatPlan, firWork := PWork
    shapeDiag
    paramsEntry?
  }

/-- A typed/unboxed lowered program, demand-linked and prepared over Goldilocks
for `entry` (`Prog::main<i>` or a custom `--entry-name` alias). -/
structure TypedLinked where
  lowered : TypedLower.LoweredProgram
  shapeAccepted : Bool
  program : Aiur.Modules.Program F
  entry : String
  exportRep : TypedRep.Rep
  prepared : Aiur.Modules.Prepared program
  resolvedGroups : List (String × List String) := []
  aliasSpec? : Option CompressionIntrinsics.AliasSpec := none
  fuelErase : FuelErase.FuelEraseResult := default
  deadFieldsErased : Nat := 0
  deadJpsErased : Nat := 0
  splitFastpathArms : Nat := 0
  bigNatPlan : BigNatLower.BigNatPlan := .empty
  firWork : Fir.Program := default
  shapeDiag : String := ""

/-- Infer & check `Fir.Shape.ShapeCert`, resolve `Schedule.byAddress`, optionally run
certified `FuelErase` and `DeadFieldErase`, lower with `TypedLower`, optionally run
`InlineFuse`, `PartialEval`, `FieldLower`, and compression intrinsic lowering / custom
entry aliasing, demand-link, and prepare over Goldilocks. -/
def linkTyped (src : Src.Program) (P : Fir.Program) (i : Nat)
    (sched : Schedule.CircuitSchedule := {})
    (inlineFuse : Bool := false)
    (partialEval : Bool := false)
    (fieldLower : Bool := false)
    (compression : CompressionOptions := {})
    (fuelErase : Bool := true)
    (fuelEraseMin : Nat := FuelErase.depthRowBound)
    (deadFieldErase : Bool := true)
    (constFold : Bool := true)
    (partialEvalTargeted : Bool := false)
    (paramsEnv? : Option Ixon.V3.Env := none) (recursiveEnv? : Option Ixon.V3.Env := none)
    (rangeEnv? : Option Ixon.V3.Env := none) (aggrEntry : AggrStreamABI.Entry := .rangeLeaf) : Except String TypedLinked := do
  let (paramsNames?, recursiveNames?, rangeNames?) ← match paramsEnv?, recursiveEnv?, rangeEnv? with
    | none, none, none => pure (none, none, none)
    | some env, none, none =>
      pure (some ((Src.AutoHints.extractNamedMap env).toOption.getD {}), none, none)
    | none, some env, none =>
      pure (none, some ((Src.AutoHints.extractNamedMap env).toOption.getD {}), none)
    | none, none, some env => do
      let names ← Src.AutoHints.extractNamedMap env
      pure (none, none, some names)
    | _, _, _ => throw "choose one structured entry ABI"
  let res ← lowerTyped src P i sched inlineFuse partialEval fieldLower .goldilocks compression
    fuelErase fuelEraseMin deadFieldErase constFold partialEvalTargeted
    paramsNames? recursiveNames? rangeNames? aggrEntry
  let program := linkedProgramWithAllPrims F
    (compression.toLinkConfig res.aliasSpec?) res.lowered
  let prepared ← Aiur.Modules.prepare program [res.entry]
  if let some (desc, root) := res.paramsEntry? then
    unless ParamsEntry.checkParamsReadersWorld prepared.environment.source desc &&
        World.checkFunction prepared.environment.source
          (ParamsEntry.paramsEntryFn desc (entryName i) (funName root)) do
      throw "params-entry: prepared entry or parameter readers failed the body check"
    if let some aliasSpec := res.aliasSpec? then
      unless ParamsEntry.checkParamsAliasEntry prepared.environment.source aliasSpec.entry aliasSpec.targetEntry do
        throw "params-entry: prepared public alias failed the body check"
  if rangeEnv?.isSome then
    let some root := res.firWork.exports[i]? | throw "aggregation step export missing"
    let d ← AggrStreamABI.layoutFor res.lowered.program root aggrEntry.slots.length
    let source := prepared.environment.source
    unless (AggrStreamABI.functions aggrEntry d root i).all (World.checkFunction source) &&
        WitnessIO.checkStarkIOFunctions source do
      throw "aggregation step entry: prepared argument or byte reader body differs"
    if let some aliasSpec := res.aliasSpec? then
      unless CompressionIntrinsics.checkAliasEntry source aliasSpec do
        throw "aggregation step entry: prepared public alias differs"
  if recursiveEnv?.isSome then
    let some root := res.firWork.exports[i]? | throw "recursive entry export missing"
    let d ← RecursiveEntry.layout res.lowered.program root
    let source := prepared.environment.source
    unless [ParamsEntry.checkU32Fn, RecursiveEntry.byteConverter d,
        RecursiveEntry.bridge d root, RecursiveEntry.wrapper i].all (World.checkFunction source) do
      throw "recursive entry: prepared argument conversion or acceptance assertion differs"
    if let some aliasSpec := res.aliasSpec? then
      unless CompressionIntrinsics.checkAliasEntry source aliasSpec do
        throw "recursive entry: prepared public alias differs"
  return {
    lowered := res.lowered
    shapeAccepted := res.shapeAccepted
    program
    entry := res.entry
    exportRep := res.exportRep
    prepared
    resolvedGroups := res.resolvedGroups
    aliasSpec? := res.aliasSpec?
    fuelErase := res.fuelErase
    deadFieldsErased := res.deadFieldsErased
    deadJpsErased := res.deadJpsErased
    splitFastpathArms := res.splitFastpathArms
    bigNatPlan := res.bigNatPlan
    firWork := res.firWork
    shapeDiag := res.shapeDiag
  }

/-- Evaluate the tier-aware world check (including `Fields::is_zero`, custom
`AliasSpec`, and referenced `Blake3`/`StarkIO`/`KzgIO`/`IxVMIO`/`KernelPrim`/
`BytesPrim`/`ContainerPrim` libraries) on any prime field `ZMod p` prepared source. -/
def typedWorldReportOfSource {p : Nat} [Fact (Nat.Prime p)]
    (s : Aiur.Generic.Source (ZMod p)) (lp : TypedLower.LoweredProgram)
    (aliasSpec? : Option CompressionIntrinsics.AliasSpec := none) : WorldReport :=
  let changed : Aiur.Generic.Program Nat :=
    { lp.program with
      functions := lp.program.functions.map fun g => { g with body := .tuple [] } }
  let tablesOk := match lp.tier with
    | .none => true
    | .byte256 => TypedWorld.checkU8ByteTable s
    | .u32 | .u64 => World.checkTables s
  let u32Ok := match lp.tier with
    | .u32 | .u64 => TypedWorld.checkU32Functions s
    | _ => true
  let u64Ok := match lp.tier with
    | .u64 => checkU64Functions s
    | _ => true
  let fieldsOk := !FieldLower.usesFieldsLibrary lp.program.functions ||
    FieldLower.checkFieldsIsZero s
  let compOk := checkAllPrimsLinkedWorld s lp aliasSpec?
  let libOk := u32Ok && u64Ok && fieldsOk && compOk
  let checkFn := CodecPrimLink.checkPreparedFunction s lp.program.enums
  let failing := (lp.program.functions.filter fun f => !checkFn f).map (·.name)
  let refuses :=
    !changed.functions.all checkFn &&
    (match lp.tier with
     | .byte256 => !World.checkTable s "U8Byte::byte_units" []
     | .u32 | .u64 => !World.checkTable s "UInt8::pair_units" []
     | .none => true)
  { tables := tablesOk, library := libOk, functions := failing.isEmpty
    failing, refuses }

/-- Evaluate the tier-aware world check on a Goldilocks typed prepared source. -/
def typedWorldReport (l : TypedLinked) : WorldReport :=
  typedWorldReportOfSource l.prepared.environment.source l.lowered l.aliasSpec?

/-- Prepare `lp` over `ZMod p` and evaluate the tier-aware world check. -/
def typedWorldReportForPrime (p : Nat) [Fact (Nat.Prime p)]
    (lp : TypedLower.LoweredProgram) (entryIdx : Nat := 0)
    (compression : CompressionOptions := {})
    (aliasSpec? : Option CompressionIntrinsics.AliasSpec := none) : Except String WorldReport := do
  let prog := linkedProgramWithAllPrims (ZMod p)
    (compression.toLinkConfig aliasSpec?) lp
  let entry := match aliasSpec? with
    | some spec => spec.entry
    | none => qualified (entryName entryIdx)
  let prepared ← Aiur.Modules.prepare prog [entry]
  return typedWorldReportOfSource prepared.environment.source lp aliasSpec?

private def dataCtorIdxD (D : IxCC.Shape.DataDecl Key.CtorKey) (k : Key.CtorKey) :
    Option (Nat × List IxCC.Shape.Shape) :=
  let rec go (i : Nat) : List (Key.CtorKey × List IxCC.Shape.Shape) → Option (Nat × List IxCC.Shape.Shape)
    | [] => none
    | (k', fl) :: rest => if k' == k then some (i, fl) else go (i + 1) rest
  go 0 D.ctors

/-- Read an unboxed typed Aiur `SourceValue (ZMod p)` back as an observation
(supporting both 56-bit `Field` and multi-limb `BigNat` fields/values). -/
def typedReadbackBigP {p : Nat} [Fact (Nat.Prime p)]
    (P : Fir.Program) (cert : Fir.Shape.ShapeCert) (feat : TypedRep.Features)
    (bigPlan : BigNatLower.BigNatPlan) (heap : Aiur.Heap (ZMod p)) :
    Nat → BigNatLower.BigRep → Aiur.SourceValue (ZMod p) → Option Sem.Obs
  | 0, _, _ => none
  | fuel + 1, .bigNat, v => (readbackLimbsP heap fuel v).map .nat
  | _ + 1, .base (.nat _), .field x => some (.nat x.val)
  | _ + 1, .base .w8, .field x => some (.nat x.val)
  | _ + 1, .base .w16, .field x => some (.nat x.val)
  | _ + 1, .base .w32, .tuple [.field b0, .field b1, .field b2, .field b3] =>
    some (.nat (b0.val + 256 * b1.val + 65536 * b2.val + 16777216 * b3.val))
  | _ + 1, .base .w64, .tuple [.field b0, .field b1, .field b2, .field b3,
                               .field b4, .field b5, .field b6, .field b7] =>
    some (.nat (Aiur.Library.U64.pack b0.val b1.val b2.val b3.val b4.val b5.val b6.val b7.val))
  | _ + 1, .base (.enum _), .construct _ name [] => do
    let idx ← (objCtorNames P).idxOf? name
    let entry ← P.ctors[idx]?
    let .src cid := entry.key | none
    return .ctor cid []
  | fuel + 1, .base (.data d), v => do
    let node ←
      if TypedRep.dataIsPtr P cert feat d then
        match v with
        | .ptr _ a => heap[a]?
        | _ => none
      else some v
    let .construct _ name ps := node | none
    let idx ← (objCtorNames P).idxOf? name
    let entry ← P.ctors[idx]?
    let .src cid := entry.key | none
    let D ← cert.data? d
    let (ci, fl) ← dataCtorIdxD D entry.key
    let fs ← (ps.zip fl).zipIdx.mapM fun ((pv, sh), fi) => do
      let fr0 := TypedRep.repOf P cert feat sh
      let fr : BigNatLower.BigRep := match fr0 with
        | .nat _ => if bigPlan.isBigDataField d ci fi then .bigNat else .base fr0
        | _ => .base fr0
      let needsPtr := match fr with
        | .bigNat => false
        | .base r => TypedRep.dataFieldNeedsPtr P cert feat d r
      let val ← if needsPtr then
        match pv with
        | .ptr _ a => heap[a]?
        | _ => none
      else some pv
      typedReadbackBigP P cert feat bigPlan heap fuel fr val
    return .ctor cid fs
  | fuel + 1, .base .obj, v => readbackP P heap (fuel + 1) v
  | _ + 1, _, _ => none

/-- Read an unboxed typed Aiur `SourceValue (ZMod p)` back as an observation. -/
def typedReadbackP {p : Nat} [Fact (Nat.Prime p)]
    (P : Fir.Program) (cert : Fir.Shape.ShapeCert) (feat : TypedRep.Features)
    (heap : Aiur.Heap (ZMod p)) (fuel : Nat) (r : TypedRep.Rep)
    (v : Aiur.SourceValue (ZMod p)) : Option Sem.Obs :=
  typedReadbackBigP P cert feat .empty heap fuel (.base r) v

/-- Read an unboxed typed Goldilocks Aiur `SourceValue` back as an observation. -/
def typedReadback (P : Fir.Program) (cert : Fir.Shape.ShapeCert) (feat : TypedRep.Features)
    (heap : Aiur.Heap F) : Nat → TypedRep.Rep → Aiur.SourceValue F → Option Sem.Obs :=
  typedReadbackP P cert feat heap

/-- Evaluate a typed linked Goldilocks entry on `Nat` inputs via Formal Aiur's fuelled evaluator. -/
def typedAiurRun (P : Fir.Program) (l : TypedLinked) (args : List Nat) (fuel : Nat := 100000000) :
    Except String (Aiur.SourceValue F × Option Sem.Obs) := do
  let hints := l.prepared.environment.source.checkedHints
    (Hints.dispatcher (fun (x : F) => x.val))
  let (value, heap) ← l.prepared.run l.entry (args.map fun n => .field (n : F)) fuel hints
  let PFeat := if l.firWork.size > 0 then l.firWork else P
  let feat := TypedRep.scanFeatures PFeat
  let topRep : BigNatLower.BigRep :=
    match l.exportRep, PFeat.exports[0]? with
    | .nat _, some fid => if l.bigNatPlan.isBigRet fid then .bigNat else .base l.exportRep
    | _, _ => .base l.exportRep
  let obs :=
    if l.aliasSpec?.any (·.assertOk) && value == .tuple [] then
      some (.nat 1)
    else
      typedReadbackBigP PFeat l.lowered.cert feat l.bigNatPlan heap 10000 topRep value
  return (value, obs)

/-- Evaluate a typed `LoweredProgram` over an arbitrary prime field `ZMod p` via
Formal Aiur's fuelled evaluator, returning `(reprStr value, observation)`. -/
def typedAiurRunForPrime (p : Nat) [Fact (Nat.Prime p)]
    (P : Fir.Program) (lp : TypedLower.LoweredProgram) (exportRep : TypedRep.Rep)
    (args : List Nat) (entryIdx : Nat := 0) (fuel : Nat := 100000000)
    (compression : CompressionOptions := {})
    (aliasSpec? : Option CompressionIntrinsics.AliasSpec := none)
    (bigNatPlan : BigNatLower.BigNatPlan := .empty) :
    Except String (String × Option Sem.Obs) := do
  let prog := linkedProgramWithAllPrims (ZMod p)
    (compression.toLinkConfig aliasSpec?) lp
  let entry := match aliasSpec? with
    | some spec => spec.entry
    | none => qualified (entryName entryIdx)
  let prepared ← Aiur.Modules.prepare prog [entry]
  let hints := prepared.environment.source.checkedHints
    (Hints.dispatcher (fun (x : ZMod p) => x.val))
  let (value, heap) ← prepared.run entry (args.map fun n => .field (n : ZMod p)) fuel hints
  let feat := TypedRep.scanFeatures P
  let topRep : BigNatLower.BigRep :=
    match exportRep, P.exports[entryIdx]? with
    | .nat _, some fid => if bigNatPlan.isBigRet fid then .bigNat else .base exportRep
    | _, _ => .base exportRep
  let obs :=
    if aliasSpec?.any (·.assertOk) && value == .tuple [] then
      some (.nat 1)
    else
      typedReadbackBigP P lp.cert feat bigNatPlan heap 10000 topRep value
  return (reprStr value, obs)

private def ptreqFastMembers (groups : List (String × List String)) : List String :=
  ((groups.find? (·.1 == "ixvm_ptreq_fast")).map Prod.snd).getD []

private def chipMaxDegMapOf {FieldTy : Type} (chips : List (Aiur.Circuit.Chip FieldTy)) :
    Std.HashMap String Nat :=
  chips.foldl (init := {}) fun m c =>
    m.insert c.name (c.constraints.foldl (fun acc p => max acc p.degree) 2)

/-- Filter an explicit external group plan (`--group-plan PATH`) to present non-entry
chips with deduplicated membership and constraint degree `≤ maxMemberConstraintDeg`
(matching `Aiur.Optimized.Grouping.candidate`'s cap-5 ceiling when `maxDegree ≥ 5`),
preserving eligible 1-member lookup-compaction groups (`calls + mem ≥ 2`, non-colliding
group name) and re-wrapping leftover ungrouped non-entry `Prog::*` singletons with
`calls + mem ≥ 2` (within normal size and degree bounds) so `Aiur.Trace.exportTraceSection`
applies profitable intra-chip lookup compaction to every surviving singleton instead of
silently bypassing `Grouping.compile`. -/
def sanitizeGroupPlan (entries : List String)
    (chips : List (String × Nat × Nat × Nat))
    (plan : List (String × List String))
    (maxColsPerMember : Nat := 1024)
    (maxGroupLookups : Nat := 512)
    (ptreqFastGroup : List String := [])
    (chipMaxDeg : Std.HashMap String Nat := {})
    (maxMemberConstraintDeg : Nat := 5) : List (String × List String) :=
  let chipInfo : Std.HashMap String (Nat × Nat) :=
    chips.foldl (init := {}) fun m (nm, cols, calls, mem) => m.insert nm (cols, calls + mem)
  let entrySet : Std.HashSet String :=
    entries.foldl (init := {}) fun s nm => s.insert nm
  let degOk (nm : String) : Bool :=
    chipMaxDeg.getD nm 2 ≤ maxMemberConstraintDeg
  let (groupsRev0, usedChips0, usedNames0) := plan.foldl
    (init := (([] : List (String × List String)), ({} : Std.HashSet String), ({} : Std.HashSet String)))
    fun (acc, usedChips, usedNames) (gName, ms) =>
      if usedNames.contains gName then (acc, usedChips, usedNames)
      else
        let (keptRev, usedChips') := ms.foldl (init := (([] : List String), usedChips)) fun (kAcc, u) nm =>
          if chipInfo.contains nm && !entrySet.contains nm && !u.contains nm && degOk nm then
            (nm :: kAcc, u.insert nm)
          else (kAcc, u)
        let kept := keptRev.reverse
        if kept.length ≥ 2 then
          let gName' := if chipInfo.contains gName then s!"{gName}_grp" else gName
          if !chipInfo.contains gName' && !usedNames.contains gName' then
            ((gName', kept) :: acc, usedChips', usedNames.insert gName')
          else (acc, usedChips, usedNames)
        else
          match kept with
          | [nm] =>
            let lk := (chipInfo[nm]?.map Prod.snd).getD 0
            let gName' :=
              if gName == nm || chipInfo.contains gName then s!"{gName}_c2" else gName
            if lk ≥ 2 && gName' != nm && !chipInfo.contains gName' && !usedNames.contains gName' then
              ((gName', [nm]) :: acc, usedChips', usedNames.insert gName')
            else (acc, usedChips, usedNames)
          | _ => (acc, usedChips, usedNames)
  -- Keep leftover ungrouped `ptrEq` fast-path wrappers together in `"ixvm_ptreq_fast"`
  -- so external group plans never dissolve narrow 1-cmp wrappers into standalone circuits.
  let (leftoverPtreqRev, usedChipsPtreq) :=
    ptreqFastGroup.foldl (init := (([] : List String), usedChips0)) fun (kAcc, u) nm =>
      if chipInfo.contains nm && !entrySet.contains nm && !u.contains nm && degOk nm then
        (nm :: kAcc, u.insert nm)
      else (kAcc, u)
  let leftoverPtreq := leftoverPtreqRev.reverse
  let (groupsRev, usedChips, usedNames) :=
    if leftoverPtreq.length ≥ 2 then
      let ptName := if usedNames0.contains "ixvm_ptreq_fast" || chipInfo.contains "ixvm_ptreq_fast" then
        "Prog::ixvm_ptreq_fast_plan" else "ixvm_ptreq_fast"
      if !usedNames0.contains ptName && !chipInfo.contains ptName then
        ((ptName, leftoverPtreq) :: groupsRev0, usedChipsPtreq, usedNames0.insert ptName)
      else (groupsRev0, usedChips0, usedNames0)
    else (groupsRev0, usedChips0, usedNames0)
  let (finalRev, _, _) := chips.foldl
    (init := (groupsRev, usedNames, (0 : Nat)))
    fun (acc, uNames, idx) (nm, cols, calls, mem) =>
      let lk := calls + mem
      if nm.startsWith "Prog::" && !entrySet.contains nm && !usedChips.contains nm && degOk nm &&
          lk ≥ 2 && cols ≤ maxColsPerMember && lk ≤ maxGroupLookups then
        let candName := s!"Prog::c2_plan_{idx}"
        if !chipInfo.contains candName && !uNames.contains candName then
          ((candName, [nm]) :: acc, uNames.insert candName, idx + 1)
        else (acc, uNames, idx + 1)
      else (acc, uNames, idx)
  finalRev.reverse

/-- Compile a typed linked Goldilocks program in a single parallel pass
(`Trace.compileAndReplayPar`, with optional per-chip `DegreeBudget.layOutQuotientAware`,
budget check, and optional `--auto-group` or explicit `--group-plan`), returning chip
stats, serialized `.ixa`, program-only package bytes, and BLAKE3 digests. -/
def compileTypedPackage (l : TypedLinked)
    (sched : Schedule.CircuitSchedule := {})
    (kind : CompiledCert.ArtifactKind := .program)
    (args : List Nat := [])
    (degreeBudget : Bool := false)
    (logBlowup : Nat := 2)
    (autoGroup : Bool := false)
    (autoGroupMaxMembers : Nat := 24)
    (groupPlan? : Option (List (String × List String)) := none)
    (autoGroupPolicy : AutoGroupPolicy := .conservative)
    (autoGroupProfile : AutoGroupProfile := {}) : Except String Compiled := do
  let cp ←
    Aiur.Trace.compileAndReplayPar l.prepared.environment.source l.prepared.entries
      sched.aiurConfig degreeBudget logBlowup Aiur.Optimized.DegreeBudget.v6ExtDegree false
  let (artifact, replays, chosenMaxDegree) := (cp.artifact, cp.replays, cp.maxChosenDegree)
  let execution ← l.prepared.exportExecutionFromInlined cp.program cp.typechecked
  let chips := artifact.system.chips.map fun c =>
    (c.name, c.numVars, c.sends.length, c.memory.length)
  let summary : Schedule.CircuitSummary :=
    { chips := chips.map fun (name, columns, calls, memory) => { name, columns, calls, memory } }
  summary.checkBudget sched.budget
  let maxPlanDeg := if artifact.config.maxDegree ≥ 5 then 5 else 3
  let finalGroups := match groupPlan? with
    | some plan =>
      sanitizeGroupPlan artifact.entries chips plan
        (ptreqFastGroup := ptreqFastMembers l.resolvedGroups)
        (chipMaxDeg := chipMaxDegMapOf artifact.system.chips)
        (maxMemberConstraintDeg := maxPlanDeg)
    | none =>
      let chipMetrics := chipGroupMetricsMapOf ZMod.val artifact.system.chips
      let mergedGroups := sched.groups.foldl (init := l.resolvedGroups) fun acc (g, cs) =>
        cs.foldl (fun acc' c => addToGroup acc' g c) acc
      let (boundedGroups, pinnedSingles) := splitOversizedGroups chips mergedGroups autoGroupMaxMembers
        (chipMetrics := chipMetrics) (maxMemberConstraintDeg := maxPlanDeg)
      if autoGroup then
        let hotChips := if autoGroupPolicy == .conservative || autoGroupProfile.rows?.isSome then {}
          else staticHotChipsOf artifact.system.chips
        buildAutoGroupsWithPolicy autoGroupPolicy artifact.entries chips boundedGroups
          autoGroupMaxMembers (chipMetrics := chipMetrics) (pinnedSingletons := pinnedSingles)
          (maxMemberConstraintDeg := maxPlanDeg) (hotChips := hotChips)
          (profile := autoGroupProfile)
      else boundedGroups
  let physical ← Aiur.Optimized.Physical.prepare artifact
  let (execution, trace) ← Aiur.Trace.exportPreparedPlanWithEncoding .narrow modulus ZMod.val
    cp.program artifact physical execution finalGroups (some replays)
  let programBytes ← Aiur.Artifact.package execution modulus ZMod.val none
  let bytes ← match kind with
    | .program => Aiur.Artifact.package execution modulus ZMod.val (some trace)
    | .execution => Aiur.Artifact.execution execution modulus ZMod.val (some trace) args [] #[]
  return {
    chips, kind, bytes
    digest := Ixon.Address.blake3Pure bytes
    programBytes
    programDigest := Ixon.Address.blake3Pure programBytes
    artifactFormatVersion := Aiur.Artifact.formatVersion
    chosenMaxDegree
    groupCount := finalGroups.length
  }

/-- The column budget of a compiled system at `logBlowup` (`DegreeBudget.budgetAnalysis`), as
one line: chips, raw, stage-1 and stage-2 columns, the weighted column cost
`DegreeBudget.betterReport` compares, the widest chip, and how many chips have a constraint of
degree above three. A report line; it decides nothing. -/
def budgetLine {FieldTy : Type} [Field FieldTy] [DecidableEq FieldTy]
    (system : Aiur.Circuit.System FieldTy) (maxDegree logBlowup : Nat) : String :=
  let rep := Aiur.Optimized.DegreeBudget.budgetAnalysis system maxDegree logBlowup
  let over3 := (rep.chips.filter fun c => c.userMaxDegree > 3).length
  s!"chips {system.chips.length}, raw columns {rep.totalRawCols}, stage-1 columns \
    {rep.totalStage1Cols}, stage-2 columns {rep.totalStage2Cols}, stage-1+2 columns \
    {rep.totalCols}, weighted column cost {rep.totalWeightedCost}, widest chip \
    {rep.maxChipCols}, max quotient degree {rep.maxQuotientDegree}, chips with a constraint \
    of degree above 3: {over3}"

/-- `IO` wrapper around the exact `compileTypedPackage` steps that prints a per-stage
millisecond timing breakdown (`exportExec`, `compileAndReplay`, `physical`, `exportPlan`,
`package`, `blake3`) and hashes `bytes`/`programBytes` concurrently. -/
def compileTypedPackageIO (l : TypedLinked)
    (sched : Schedule.CircuitSchedule := {})
    (kind : CompiledCert.ArtifactKind := .program)
    (args : List Nat := [])
    (degreeBudget : Bool := false)
    (logBlowup : Nat := 2)
    (autoGroup : Bool := false)
    (autoGroupMaxMembers : Nat := 24)
    (groupPlan? : Option (List (String × List String)) := none)
    (autoGroupPolicy : AutoGroupPolicy := .conservative)
    (autoGroupProfile : AutoGroupProfile := {}) : IO Compiled := do
  let t0 ← IO.monoMsNow
  let cp ←
    Aiur.Trace.compileAndReplayParTimedIO l.prepared.environment.source l.prepared.entries
      sched.aiurConfig degreeBudget logBlowup Aiur.Optimized.DegreeBudget.v6ExtDegree false
  let (artifact, replays, chosenMaxDegree) := (cp.artifact, cp.replays, cp.maxChosenDegree)
  let t2 ← IO.monoMsNow
  IO.println s!"budget (per-chip degrees): {budgetLine artifact.system chosenMaxDegree logBlowup}"
  let execution ← IO.ofExcept (l.prepared.exportExecutionFromInlined cp.program cp.typechecked)
  let t2b ← IO.monoMsNow
  let execMs := t2b - t2
  IO.println s!"export-exec: {execMs}ms"
  let chips := artifact.system.chips.map fun c =>
    (c.name, c.numVars, c.sends.length, c.memory.length)
  let summary : Schedule.CircuitSummary :=
    { chips := chips.map fun (name, columns, calls, memory) => { name, columns, calls, memory } }
  IO.ofExcept (summary.checkBudget sched.budget)
  let maxPlanDeg := if artifact.config.maxDegree ≥ 5 then 5 else 3
  let finalGroups ← match groupPlan? with
    | some plan => do
      let maxDegMap := chipMaxDegMapOf artifact.system.chips
      let overDeg :=
        plan.flatMap fun (gName, ms) =>
          ms.filterMap fun nm =>
            let d := maxDegMap.getD nm 2
            if d > maxPlanDeg then some s!"{nm}({gName},deg={d})" else none
      unless overDeg.isEmpty do
        IO.println s!"group-plan: left {overDeg.length} member(s) standalone \
          (constraint degree > {maxPlanDeg} exceeds Grouping.compile cap={maxPlanDeg}): {", ".intercalate overDeg}"
      pure (sanitizeGroupPlan artifact.entries chips plan
        (ptreqFastGroup := ptreqFastMembers l.resolvedGroups)
        (chipMaxDeg := maxDegMap)
        (maxMemberConstraintDeg := maxPlanDeg))
    | none => do
      let chipMetrics ← chipGroupMetricsMapParIO ZMod.val artifact.system.chips
      let mergedGroups := sched.groups.foldl (init := l.resolvedGroups) fun acc (g, cs) =>
        cs.foldl (fun acc' c => addToGroup acc' g c) acc
      let (boundedGroups, pinnedSingles) := splitOversizedGroups chips mergedGroups autoGroupMaxMembers
        (chipMetrics := chipMetrics) (maxMemberConstraintDeg := maxPlanDeg)
      let hotChips := if autoGroup && autoGroupPolicy != .conservative && autoGroupProfile.rows?.isNone then
          staticHotChipsOf artifact.system.chips
        else {}
      let groups := if autoGroup then buildAutoGroupsWithPolicy autoGroupPolicy artifact.entries chips
          boundedGroups autoGroupMaxMembers (chipMetrics := chipMetrics)
          (pinnedSingletons := pinnedSingles) (maxMemberConstraintDeg := maxPlanDeg)
          (hotChips := hotChips) (profile := autoGroupProfile)
        else boundedGroups
      if autoGroup then
        let tierTag :=
          match autoGroupProfile.rows? with
          | some _ =>
            let (nHot, nWarm, nCold) : Nat × Nat × Nat :=
              chips.foldl (init := (0, 0, 0)) fun (h, w, c) (entry : String × Nat × Nat × Nat) =>
                match (chipAutoGroupTier autoGroupProfile hotChips entry.1).1 with
                | .hot => (h + 1, w, c)
                | .warm => (h, w + 1, c)
                | .cold => (h, w, c + 1)
            s!"profile(≥{autoGroupProfile.hotRowThreshold}/≥{autoGroupProfile.coldRowThreshold}), hot={nHot}, warm={nWarm}, cold={nCold}"
          | none => s!"static, hot={hotChips.size}"
        IO.println s!"auto-group[{autoGroupPolicy.name}, {tierTag}]: \
          {autoGroupStatsLine artifact.entries chips groups chipMetrics}"
      pure groups
  let physical ← IO.ofExcept (Aiur.Optimized.Physical.prepare artifact)
  let t3 ← IO.monoMsNow
  IO.println s!"physical: {t3 - t2b}ms (groups={finalGroups.length})"
  let (execution, trace) ← Aiur.Trace.exportPreparedPlanTimedIO .narrow modulus ZMod.val
    cp.program artifact physical execution finalGroups (some replays)
  let t4 ← IO.monoMsNow
  let progTask := Task.spawn fun _ => Aiur.Artifact.package execution modulus ZMod.val none
  let bytes ← IO.ofExcept (match kind with
    | .program => Aiur.Artifact.package execution modulus ZMod.val (some trace)
    | .execution => Aiur.Artifact.execution execution modulus ZMod.val (some trace) args [] #[])
  let programBytes ← IO.ofExcept progTask.get
  let t5 ← IO.monoMsNow
  let progDigestTask := Task.spawn fun _ => Ixon.Address.blake3Pure programBytes
  let digest := Ixon.Address.blake3Pure bytes
  let programDigest := progDigestTask.get
  let t6 ← IO.monoMsNow
  IO.println s!"compile-pkg: exportExec={execMs}ms (wait={t2b - t2}ms), compileAndReplay={t2 - t0}ms, \
    physical={t3 - t2b}ms, exportPlan={t4 - t3}ms, package={t5 - t4}ms, blake3={t6 - t5}ms"
  return {
    chips, kind, bytes
    digest
    programBytes
    programDigest
    artifactFormatVersion := Aiur.Artifact.formatVersion
    chosenMaxDegree
    groupCount := finalGroups.length
  }

/-- Certified whole-program compiler twin of `compileTypedPackageIO`: circuits come from
`Aiur.Trace.compileParallel` (equal to `Aiur.Optimized.compile` by
`Aiur.Trace.compileParallel_eq`), at one uniform `maxDegree` for every chip, in place of
`Trace.compileAndReplayPar` and its per-chip degree budgets. With `maxDegree? = none`, every
candidate of `DegreeBudget.candidateMaxDegrees logBlowup` is compiled and the one
`DegreeBudget.betterReport` prefers is kept (matching `DegreeBudget.compileQuotientAware`).
Grouping, plan export, and packaging match `compileTypedPackageIO`. -/
def compileTypedPackageCertifiedIO (l : TypedLinked)
    (sched : Schedule.CircuitSchedule := {})
    (kind : CompiledCert.ArtifactKind := .program)
    (args : List Nat := [])
    (maxDegree? : Option Nat := none)
    (logBlowup : Nat := 2)
    (autoGroup : Bool := false)
    (autoGroupMaxMembers : Nat := 24)
    (groupPlan? : Option (List (String × List String)) := none)
    (autoGroupPolicy : AutoGroupPolicy := .conservative)
    (autoGroupProfile : AutoGroupProfile := {}) : IO Compiled := do
  let t0 ← IO.monoMsNow
  let source := l.prepared.environment.source
  let entries := l.prepared.entries
  let specialized ← IO.ofExcept (Aiur.Generic.specialize source entries)
  let inlined ← IO.ofExcept
    (Aiur.Inlining.prepare specialized.program specialized.inlineNames entries)
  let program := inlined.program
  let t1 ← IO.monoMsNow
  IO.println s!"certified: specialize+inline {t1 - t0}ms (functions {program.functions.length})"
  let cands := match maxDegree? with
    | some d => [d]
    | none => Aiur.Optimized.DegreeBudget.candidateMaxDegrees logBlowup false
  let mut best : Option (Aiur.Optimized.Artifact F ×
      Aiur.Optimized.DegreeBudget.SystemBudgetReport) := none
  for d in cands do
    let config : Aiur.Optimized.Config := { sched.aiurConfig with maxDegree := d }
    let s0 ← IO.monoMsNow
    match Aiur.Trace.compileParallel program entries config with
    | .error e =>
      IO.println s!"certified: maxDegree {d}: compile failed: {e} ({(← IO.monoMsNow) - s0}ms)"
    | .ok artifact =>
      let rep := Aiur.Optimized.DegreeBudget.budgetAnalysis artifact.system d logBlowup
      IO.println s!"certified: maxDegree {d}: {budgetLine artifact.system d logBlowup} \
        ({(← IO.monoMsNow) - s0}ms)"
      best := match best with
        | some (a, b) =>
          if Aiur.Optimized.DegreeBudget.betterReport rep b then some (artifact, rep)
          else some (a, b)
        | none => some (artifact, rep)
  let some (artifact, _) := best
    | throw (IO.userError "certified: no candidate degree compiled")
  let chosenMaxDegree := artifact.config.maxDegree
  let t2 ← IO.monoMsNow
  let replayTasks ← program.functions.mapM fun func => IO.asTask <| IO.lazyPure fun _ =>
    Aiur.Trace.replayFunction program artifact.config func (entries.contains func.name)
  let replays ← replayTasks.mapM fun replay => do IO.ofExcept (← IO.wait replay)
  let t3 ← IO.monoMsNow
  IO.println s!"certified: chosen maxDegree {chosenMaxDegree}; replays {t3 - t2}ms"
  let execution ← IO.ofExcept (l.prepared.exportExecutionFromInlined program inlined.valid.1)
  let t3b ← IO.monoMsNow
  IO.println s!"export-exec: {t3b - t3}ms"
  let chips := artifact.system.chips.map fun c =>
    (c.name, c.numVars, c.sends.length, c.memory.length)
  let summary : Schedule.CircuitSummary :=
    { chips := chips.map fun (name, columns, calls, memory) => { name, columns, calls, memory } }
  IO.ofExcept (summary.checkBudget sched.budget)
  let maxPlanDeg := if artifact.config.maxDegree ≥ 5 then 5 else 3
  let finalGroups ← match groupPlan? with
    | some plan =>
      pure (sanitizeGroupPlan artifact.entries chips plan
        (ptreqFastGroup := ptreqFastMembers l.resolvedGroups)
        (chipMaxDeg := chipMaxDegMapOf artifact.system.chips)
        (maxMemberConstraintDeg := maxPlanDeg))
    | none => do
      let chipMetrics ← chipGroupMetricsMapParIO ZMod.val artifact.system.chips
      let mergedGroups := sched.groups.foldl (init := l.resolvedGroups) fun acc (g, cs) =>
        cs.foldl (fun acc' c => addToGroup acc' g c) acc
      let (boundedGroups, pinnedSingles) :=
        splitOversizedGroups chips mergedGroups autoGroupMaxMembers
          (chipMetrics := chipMetrics) (maxMemberConstraintDeg := maxPlanDeg)
      let hotChips := if autoGroup && autoGroupPolicy != .conservative && autoGroupProfile.rows?.isNone then
          staticHotChipsOf artifact.system.chips
        else {}
      let groups := if autoGroup then buildAutoGroupsWithPolicy autoGroupPolicy artifact.entries chips
          boundedGroups autoGroupMaxMembers (chipMetrics := chipMetrics)
          (pinnedSingletons := pinnedSingles) (maxMemberConstraintDeg := maxPlanDeg)
          (hotChips := hotChips) (profile := autoGroupProfile)
        else boundedGroups
      if autoGroup then
        let tierTag :=
          match autoGroupProfile.rows? with
          | some _ =>
            let (nHot, nWarm, nCold) : Nat × Nat × Nat :=
              chips.foldl (init := (0, 0, 0)) fun (h, w, c) (entry : String × Nat × Nat × Nat) =>
                match (chipAutoGroupTier autoGroupProfile hotChips entry.1).1 with
                | .hot => (h + 1, w, c)
                | .warm => (h, w + 1, c)
                | .cold => (h, w, c + 1)
            s!"profile(≥{autoGroupProfile.hotRowThreshold}/≥{autoGroupProfile.coldRowThreshold}), hot={nHot}, warm={nWarm}, cold={nCold}"
          | none => s!"static, hot={hotChips.size}"
        IO.println s!"auto-group[{autoGroupPolicy.name}, {tierTag}]: \
          {autoGroupStatsLine artifact.entries chips groups chipMetrics}"
      pure groups
  let physical ← IO.ofExcept (Aiur.Optimized.Physical.prepare artifact)
  let t4 ← IO.monoMsNow
  IO.println s!"physical: {t4 - t3b}ms (groups={finalGroups.length})"
  let (execution, trace) ← Aiur.Trace.exportPreparedPlanTimedIO .narrow modulus ZMod.val
    program artifact physical execution finalGroups (some replays)
  let t5 ← IO.monoMsNow
  let progTask := Task.spawn fun _ => Aiur.Artifact.package execution modulus ZMod.val none
  let bytes ← IO.ofExcept (match kind with
    | .program => Aiur.Artifact.package execution modulus ZMod.val (some trace)
    | .execution => Aiur.Artifact.execution execution modulus ZMod.val (some trace) args [] #[])
  let programBytes ← IO.ofExcept progTask.get
  let t6 ← IO.monoMsNow
  let progDigestTask := Task.spawn fun _ => Ixon.Address.blake3Pure programBytes
  let digest := Ixon.Address.blake3Pure bytes
  let programDigest := progDigestTask.get
  let t7 ← IO.monoMsNow
  IO.println s!"compile-pkg (certified): specializeInline={t1 - t0}ms, compileCandidates={t2 - t1}ms, \
    replays={t3 - t2}ms, exportExec={t3b - t3}ms, physical={t4 - t3b}ms, exportPlan={t5 - t4}ms, \
    package={t6 - t5}ms, blake3={t7 - t6}ms"
  return {
    chips, kind, bytes
    digest
    programBytes
    programDigest
    artifactFormatVersion := Aiur.Artifact.formatVersion
    chosenMaxDegree
    groupCount := finalGroups.length
  }

/-- Prepare, check world, optimize in one parallel pass (with optional per-chip
`DegreeBudget.layOutQuotientAware`), check budget, optionally auto-group or apply an
explicit `--group-plan`, export trace plan (wide v3 for 256-bit primes, narrow v2 for
64-bit), and serialize both the full `.ixa` artifact and program-only package over
**any** prime field `ZMod p` (`Goldilocks`, `BN254` `Fr`, `BLS12-381` `Fr`). -/
def compileTypedForPrime (p : Nat) [Fact (Nat.Prime p)]
    (lp : TypedLower.LoweredProgram)
    (entryIdx : Nat := 0)
    (sched : Schedule.CircuitSchedule := {})
    (resolvedGroups : List (String × List String) := [])
    (kind : CompiledCert.ArtifactKind := .program)
    (args : List Nat := [])
    (degreeBudget : Bool := false)
    (logBlowup : Nat := 2)
    (compression : CompressionOptions := {})
    (aliasSpec? : Option CompressionIntrinsics.AliasSpec := none)
    (autoGroup : Bool := false)
    (autoGroupMaxMembers : Nat := 24)
    (groupPlan? : Option (List (String × List String)) := none)
    (autoGroupPolicy : AutoGroupPolicy := .conservative)
    (autoGroupProfile : AutoGroupProfile := {}) : Except String Compiled := do
  let prog := linkedProgramWithAllPrims (ZMod p)
    (compression.toLinkConfig aliasSpec?) lp
  let entry := match aliasSpec? with
    | some spec => spec.entry
    | none => qualified (entryName entryIdx)
  let prepared ← Aiur.Modules.prepare prog [entry]
  let world := typedWorldReportOfSource prepared.environment.source lp aliasSpec?
  unless world.ok do
    throw s!"world check failed for entry {entry} over prime modulus {p}"
  let isWide := p ≥ 2 ^ 64
  let extDeg := if isWide then 1 else Aiur.Optimized.DegreeBudget.v6ExtDegree
  let cp ←
    Aiur.Trace.compileAndReplayPar prepared.environment.source prepared.entries
      sched.aiurConfig degreeBudget logBlowup extDeg false
  let (artifact, replays, chosenMaxDegree) := (cp.artifact, cp.replays, cp.maxChosenDegree)
  let execution ← prepared.exportExecutionFromInlined cp.program cp.typechecked
  let chips := artifact.system.chips.map fun c =>
    (c.name, c.numVars, c.sends.length, c.memory.length)
  let summary : Schedule.CircuitSummary :=
    { chips := chips.map fun (name, columns, calls, memory) => { name, columns, calls, memory } }
  summary.checkBudget sched.budget
  let maxPlanDeg := if artifact.config.maxDegree ≥ 5 then 5 else 3
  let finalGroups := match groupPlan? with
    | some plan =>
      sanitizeGroupPlan artifact.entries chips plan
        (ptreqFastGroup := ptreqFastMembers resolvedGroups)
        (chipMaxDeg := chipMaxDegMapOf artifact.system.chips)
        (maxMemberConstraintDeg := maxPlanDeg)
    | none =>
      let chipMetrics := chipGroupMetricsMapOf ZMod.val artifact.system.chips
      let mergedGroups := sched.groups.foldl (init := resolvedGroups) fun acc (g, cs) =>
        cs.foldl (fun acc' c => addToGroup acc' g c) acc
      let (boundedGroups, pinnedSingles) := splitOversizedGroups chips mergedGroups autoGroupMaxMembers
        (chipMetrics := chipMetrics) (maxMemberConstraintDeg := maxPlanDeg)
      if autoGroup then
        let hotChips := if autoGroupPolicy == .conservative || autoGroupProfile.rows?.isSome then {}
          else staticHotChipsOf artifact.system.chips
        buildAutoGroupsWithPolicy autoGroupPolicy artifact.entries chips boundedGroups
          autoGroupMaxMembers (chipMetrics := chipMetrics) (pinnedSingletons := pinnedSingles)
          (maxMemberConstraintDeg := maxPlanDeg) (hotChips := hotChips)
          (profile := autoGroupProfile)
      else boundedGroups
  let physical ← Aiur.Optimized.Physical.prepare artifact
  let encoding : Aiur.Ixon.FieldEncoding := if isWide then .wide else .narrow
  let (execution, trace) ← Aiur.Trace.exportPreparedPlanWithEncoding encoding p ZMod.val
    cp.program artifact physical execution finalGroups (some replays)
  let programBytes ←
    if isWide then
      Aiur.Artifact.packageWide execution p ZMod.val none
    else
      Aiur.Artifact.package execution p ZMod.val none
  let bytes ← match kind with
    | .program =>
      if isWide then
        Aiur.Artifact.packageWide execution p ZMod.val (some trace)
      else
        Aiur.Artifact.package execution p ZMod.val (some trace)
    | .execution =>
      if isWide then
        throw s!"execution packages (--exec) require a 64-bit prime; omit --exec for wide v3 package over modulus {p}"
      else
        Aiur.Artifact.execution execution p ZMod.val (some trace) args [] #[]
  let fmtVer := if isWide then Aiur.Artifact.wideFormatVersion else Aiur.Artifact.formatVersion
  return {
    chips, kind, bytes
    digest := Ixon.Address.blake3Pure bytes
    programBytes
    programDigest := Ixon.Address.blake3Pure programBytes
    artifactFormatVersion := fmtVer
    chosenMaxDegree
    groupCount := finalGroups.length
  }

/-- Compile a typed `LoweredProgram` for any of the 3 target fields
(`goldilocks`, `bn254`, `bls12-381`). -/
def compileTypedForField (target : FieldTarget)
    (lp : TypedLower.LoweredProgram)
    (entryIdx : Nat := 0)
    (sched : Schedule.CircuitSchedule := {})
    (resolvedGroups : List (String × List String) := [])
    (kind : CompiledCert.ArtifactKind := .program)
    (args : List Nat := [])
    (degreeBudget : Bool := false)
    (logBlowup : Nat := 2)
    (compression : CompressionOptions := {})
    (aliasSpec? : Option CompressionIntrinsics.AliasSpec := none)
    (autoGroup : Bool := false)
    (autoGroupMaxMembers : Nat := 24)
    (groupPlan? : Option (List (String × List String)) := none)
    (autoGroupPolicy : AutoGroupPolicy := .conservative)
    (autoGroupProfile : AutoGroupProfile := {}) : Except String Compiled :=
  match target with
  | .goldilocks =>
    compileTypedForPrime FieldLower.goldilocksModulus lp entryIdx sched resolvedGroups
      kind args degreeBudget logBlowup compression aliasSpec? autoGroup autoGroupMaxMembers groupPlan?
      autoGroupPolicy autoGroupProfile
  | .bn254 =>
    compileTypedForPrime FieldLower.bn254Modulus lp entryIdx sched resolvedGroups
      kind args degreeBudget logBlowup compression aliasSpec? autoGroup autoGroupMaxMembers groupPlan?
      autoGroupPolicy autoGroupProfile
  | .bls12381 =>
    compileTypedForPrime FieldLower.bls12381Modulus lp entryIdx sched resolvedGroups
      kind args degreeBudget logBlowup compression aliasSpec? autoGroup autoGroupMaxMembers groupPlan?
      autoGroupPolicy autoGroupProfile

/-- Per-chip stats for a typed linked Goldilocks program (with optional per-chip `DegreeBudget`). -/
def typedChipStats (l : TypedLinked) (sched : Schedule.CircuitSchedule := {})
    (degreeBudget : Bool := false) (logBlowup : Nat := 2) :
    Except String (List (String × Nat × Nat × Nat)) := do
  let cp ←
    Aiur.Trace.compileAndReplayPar l.prepared.environment.source l.prepared.entries
      sched.aiurConfig degreeBudget logBlowup Aiur.Optimized.DegreeBudget.v6ExtDegree false
  return cp.artifact.system.chips.map fun c =>
    (c.name, c.numVars, c.sends.length, c.memory.length)

/-- Per-chip stats (and chosen `maxDegree`) for a typed `LoweredProgram` over `ZMod p`. -/
def typedChipStatsForPrime (p : Nat) [Fact (Nat.Prime p)]
    (lp : TypedLower.LoweredProgram) (entryIdx : Nat := 0)
    (sched : Schedule.CircuitSchedule := {})
    (degreeBudget : Bool := false) (logBlowup : Nat := 2)
    (compression : CompressionOptions := {})
    (aliasSpec? : Option CompressionIntrinsics.AliasSpec := none) :
    Except String (List (String × Nat × Nat × Nat) × Nat) := do
  let prog := linkedProgramWithAllPrims (ZMod p)
    (compression.toLinkConfig aliasSpec?) lp
  let entry := match aliasSpec? with
    | some spec => spec.entry
    | none => qualified (entryName entryIdx)
  let prepared ← Aiur.Modules.prepare prog [entry]
  let isWide := p ≥ 2 ^ 64
  let extDeg := if isWide then 1 else Aiur.Optimized.DegreeBudget.v6ExtDegree
  let cp ←
    Aiur.Trace.compileAndReplayPar prepared.environment.source prepared.entries
      sched.aiurConfig degreeBudget logBlowup extDeg false
  let chips := cp.artifact.system.chips.map fun c =>
    (c.name, c.numVars, c.sends.length, c.memory.length)
  return (chips, cp.maxChosenDegree)

/-- Per-chip stats (and chosen `maxDegree`) for a typed `LoweredProgram` over any `FieldTarget`. -/
def typedChipStatsForField (target : FieldTarget)
    (lp : TypedLower.LoweredProgram) (entryIdx : Nat := 0)
    (sched : Schedule.CircuitSchedule := {})
    (degreeBudget : Bool := false) (logBlowup : Nat := 2)
    (compression : CompressionOptions := {})
    (aliasSpec? : Option CompressionIntrinsics.AliasSpec := none) :
    Except String (List (String × Nat × Nat × Nat) × Nat) :=
  match target with
  | .goldilocks =>
    typedChipStatsForPrime FieldLower.goldilocksModulus lp entryIdx sched degreeBudget logBlowup
      compression aliasSpec?
  | .bn254 =>
    typedChipStatsForPrime FieldLower.bn254Modulus lp entryIdx sched degreeBudget logBlowup
      compression aliasSpec?
  | .bls12381 =>
    typedChipStatsForPrime FieldLower.bls12381Modulus lp entryIdx sched degreeBudget logBlowup
      compression aliasSpec?

/-! ## Phase 2.2d Tier-2 `guess` Front-End, Lowering & Universal Advice Package -/

/-- Collect the definition keys reachable from `roots` through computational bodies only
(`proofs := false`), stopping at pinned primitives and pinned word operations (which are
already resolved by `Table.build` via `.prim` / `.word` without unfolding their `Init`
bodies). Used by `frontWithHints` to scope `Src.AutoHints.discover` so auto-discovered
`Init` and proof-closure equations never pull transitive proof closures into `Ingress.reach`. -/
private def runtimeReachLoop (env : Ixon.V3.Env) (pins : Src.Pins)
    (maxObjectBytes maxSharing : Nat) :
    Nat → Src.AddrMap Unit → Src.AddrMap Unit → Array Ixon.Address → Nat → Src.AddrMap Unit
  | 0, _, defs, _, _ => defs
  | fuel + 1, seen, defs, queue, qi =>
    match queue[qi]? with
    | none => defs
    | some a =>
      let qi := qi + 1
      if seen.contains a then
        runtimeReachLoop env pins maxObjectBytes maxSharing fuel seen defs queue qi
      else
        let seen := seen.insert a ()
        if (Src.Pinned.primAt? pins a).isSome then
          runtimeReachLoop env pins maxObjectBytes maxSharing fuel seen defs queue qi
        else
          match Src.Pinned.wordAt? pins a with
          | some (w, _) =>
            let defs := defs.insert a ()
            let defs := match pins.wordOp? w .ofNat with
              | some ofNat => defs.insert (Src.Pinned.addrOfNat ofNat) ()
              | none => defs
            runtimeReachLoop env pins maxObjectBytes maxSharing fuel seen defs queue qi
          | none =>
            match env.consts.get? a with
            | none => runtimeReachLoop env pins maxObjectBytes maxSharing fuel seen defs queue qi
            | some bytes =>
              match Src.Ingress.decodeRead bytes false maxObjectBytes maxSharing with
              | .error _ => runtimeReachLoop env pins maxObjectBytes maxSharing fuel seen defs queue qi
              | .ok c =>
                let defs := (Src.Ingress.definitionKeys a c).foldl (init := defs) fun acc k =>
                  if (Src.Pinned.primAt? pins k).isNone then acc.insert k () else acc
                let queue := (Src.Ingress.edges c false).foldl (init := queue) fun q b =>
                  if seen.contains b then q else q.push b
                runtimeReachLoop env pins maxObjectBytes maxSharing fuel seen defs queue qi

private def runtimeReachableDefs (env : Ixon.V3.Env) (pins : Src.Pins)
    (maxObjectBytes maxSharing : Nat) (roots : Array Ixon.Address) : Src.AddrMap Unit :=
  runtimeReachLoop env pins maxObjectBytes maxSharing Src.Ingress.walkFuel {} {} roots 0

/-- Front-end ingress + `produceFir` + `runFir` with Tier-2 `guess` support:
1. Parses `equations` (`ixcc/k1-equations/1`) containing `"guesses"` (and optional `"equations"`).
2. Adds every `guess` checker address as a temporary root and adds both guess subjects and
   checkers to `budgets.«inline».noInline` so `Lam.erase`, `Anf.Inline`, and `Fir.lower` keep
   both `f` and `c` intact as distinct `Fir` functions.
3. If `"equations"` / `"theorems"` has no `.eqn`/`.word` proposals (as in `ix compile
   --circuit-guesses-out`), scopes `Src.AutoHints.discover env pins` to non-primitive,
   non-lazy definitions reachable from `chosen ++ checkerRoots` with `proofs := false`, so
   recursive runtime functions (e.g. `egcdStep`) still unfold cleanly in the companion advice
   program without dragging `Init` or transitive guess-proof closures into `Ingress.reach`.
4. Strips the extra checker exports back to the original user root count after `runFir`. -/
private def frontWithHints (env : Ixon.V3.Env) (sidecar : Src.Hints)
    (extraProposals : Array Src.Proposal) (roots : List String)
    (limits : Ix.Kernel.Admission.Limits)
    (noInlineAddrs : List Ixon.Address)
    (opts : FrontOptions) : Except String Front := do
  let acc ← (Src.KernelFront.accept env limits).mapError fun r =>
    s!"ingress: kernel: {r.report}"
  let () ← (Src.KernelFront.defaultModeCheck acc).mapError fun r =>
    s!"ingress: mode-check: {r.report}"
  let pins := Src.KernelFront.pinsOfTable acc.table
  let chosen : Array (Ixon.Address × Option String) ←
    if !roots.isEmpty then
      (Src.AutoHints.resolveRoots env roots).mapError fun m => s!"cli: cli.root: {m}"
    else if !sidecar.roots.isEmpty then
      pure sidecar.roots
    else
      (Src.AutoHints.resolveRoots env []).mapError fun m => s!"cli: cli.root: {m}"
  let sidecarGuessSubjects : Array Ixon.Address :=
    sidecar.proposals.foldl (init := #[]) fun acc p =>
      if p.kind == .guess then acc.push p.subject else acc
  let extraFiltered : Array Src.Proposal :=
    extraProposals.filter fun p =>
      !(p.kind == .guess && sidecarGuessSubjects.contains p.subject)
  let mergedSidecarProposals := sidecar.proposals ++ extraFiltered
  let origRootCount := chosen.size
  let checkerRoots : Array (Ixon.Address × Option String) :=
    mergedSidecarProposals.foldl (init := #[]) fun acc p =>
      if p.kind == .guess then
        match p.checker? with
        | some chkAddr =>
          if chosen.any (·.1 == chkAddr) || acc.any (·.1 == chkAddr) then acc
          else acc.push (chkAddr, some s!"__guess_checker_{acc.size}")
        | none => acc
      else acc
  let allRoots := chosen ++ checkerRoots
  let names := allRoots.toList.zipIdx.map fun ((_, n), i) => n.getD s!"root{i}"
  let namedRoots := allRoots.zipIdx.map fun ((a, n), i) => (a, some (n.getD s!"root{i}"))
  let hasEqn := mergedSidecarProposals.any fun p => p.kind == .eqn || p.kind == .word
  let proposals0 :=
    if hasEqn then mergedSidecarProposals
    else
      let runtimeDefs := runtimeReachableDefs env pins opts.maxObjectBytes opts.maxSharing
        (allRoots.map (·.1))
      let isLazy (a : Ixon.Address) : Bool :=
        let n := Src.Pinned.addrNat a
        Src.Pinned.lazyPins.any fun (p, _) => p == n
      let auto := (Src.AutoHints.discover env pins).filter fun p =>
        runtimeDefs.contains p.subject &&
        (Src.Pinned.primAt? pins p.subject).isNone &&
        (p.kind != .eqn || ((Src.Pinned.wordAt? pins p.subject).isNone && !isLazy p.subject))
      auto ++ mergedSidecarProposals
  let proposals := appendInlineProposals proposals0 opts.inlineAddrs
  let hints : Src.Hints := { roots := namedRoots, proposals }
  let records ← (Src.Ingress.reach env (Src.Ingress.Seeds.of hints pins) opts.maxObjectBytes opts.maxSharing).mapError fun m =>
    s!"ingress: decode: {m}"
  let p ← (Src.Ingress.readConsts env records (namedRoots.map (·.1))).mapError fun m =>
    s!"ingress: ingress: {m}"
  let p := { p with known := { pins } }
  let p := { p with known := Src.Pinned.known p }
  let rd ← (Src.KernelFront.Reading.build acc p).mapError fun m =>
    s!"ingress: faithful: {m}"
  let input : Recheck.Input :=
    { env, hints, program := p, names, kernel := { acc, rd, fe := Ix.Kernel.mkFEnv acc.env } }
  let guessNoInline : List Key.GKey :=
    proposals.toList.flatMap fun pr =>
      if pr.kind == .guess then
        let sKeys := match p.lookup pr.subject with
          | some cid => [Key.GKey.const cid []]
          | none => []
        let cKeys := match pr.checker?.bind p.lookup with
          | some cid => [Key.GKey.const cid []]
          | none => []
        sKeys ++ cKeys
      else []
  let input := withFragmentHints opts input
  let baseCfg0 := applyFrontOptions (Recheck.Config.forInput {} input) p noInlineAddrs opts
  let baseCfg : Recheck.Config := {
    baseCfg0 with
    budgets := {
      baseCfg0.budgets with
      «inline» := {
        baseCfg0.budgets.«inline» with
        noInline := baseCfg0.budgets.«inline».noInline ++ guessNoInline
      }
    }
  }
  let attempt (cfg : Recheck.Config) : Except Recheck.Err Front := do
    let cert ← produceFirAdaptive cfg input opts.inlineAddrs
    unless Recheck.checkCanonicalRelevance cfg input cert.table cert.relevance do
      throw { stage := .relevance, code := "relevance-canonical"
              message := "certificate relevance annotation does not match canonical annotator output" }
    let levels ← Recheck.runFir cfg input.program cert
    let fir' := { levels.fir with exports := levels.fir.exports.take origRootCount }
    let levels' := { levels with fir := fir' }
    let input' := { input with names := input.names.take origRootCount }
    return { input := input', cfg, cert, levels := levels' }
  (Compile.withRetry baseCfg attempt).mapError (·.render)

/-- Run the certified front-end on an `.ixe` closure + K1 equations/guesses JSON sidecar
(optionally merged with Ixon §7 binary-embedded guesses), automatically adding every guess
checker as a temporary FIR root (stripped from exports after lowering) and marking guess
subjects/checkers `noInline`. -/
def frontWithGuesses (bytes : ByteArray) (equations : Lean.Json) (roots : List String)
    (limits : Ix.Kernel.Admission.Limits := admissionLimitsFor defaultMaxIxeBytes)
    (noInlineAddrs : List Ixon.Address := [])
    (opts : FrontOptions := {})
    (extraProposals : Array Src.Proposal := #[]) : Except String Front := do
  let env ← (Ixon.V3.decodeAnonymousEnv bytes opts.maxIxeBytes opts.maxIxeEntries opts.maxObjectBytes).mapError fun m =>
    s!"ingress: decode: {m}"
  let sidecar ← parseHintsForEnv env equations
  frontWithHints env sidecar extraProposals roots limits noInlineAddrs opts

/-- Run the certified front-end on a standalone `.ixe` closure with Ixon §7 binary-embedded
Tier-2 `guess` proposals (zero JSON sidecars required). -/
def frontAutoWithGuesses (bytes : ByteArray) (embeddedGuesses : Array Src.Proposal)
    (roots : List String := [])
    (limits : Ix.Kernel.Admission.Limits := admissionLimitsFor defaultMaxIxeBytes)
    (noInlineAddrs : List Ixon.Address := [])
    (opts : FrontOptions := {}) : Except String Front := do
  let env ← (Ixon.V3.decodeAnonymousEnv bytes opts.maxIxeBytes opts.maxIxeEntries opts.maxObjectBytes).mapError fun m =>
    s!"ingress: decode: {m}"
  frontWithHints env { roots := #[], proposals := #[] } embeddedGuesses roots limits noInlineAddrs opts

/-- Unmodified pre-guess prepared program exposing every resolved guess subject as a
callable entrypoint for both Lean (`Hints.dispatcherWithAdvice`) and Rust
(`aiur::library::ixcc::register_advice_program`). -/
structure AdviceLinked where
  lowered : TypedLower.LoweredProgram
  program : Aiur.Modules.Program F
  entries : List String
  prepared : Aiur.Modules.Prepared program

/-- Serialize a bytecode-only `IXAIURP\0` package (no STARK trace section) for host advice
execution in `ixcc_prove --advice ADVICE.ixa`. -/
def compileAdvicePackage (adv : AdviceLinked) : Except String ByteArray := do
  let execution ← adv.prepared.exportExecution
  Aiur.Artifact.package execution modulus ZMod.val none

/-- Serialize a bytecode-only advice package over any prime field `ZMod p` (Goldilocks,
BN254 `Fr`, or BLS12-381 `Fr`) for zero-hardcoding host advice execution. -/
def compileAdvicePackageForPrime (p : Nat) [Fact (Nat.Prime p)] (adv : AdviceLinked) :
    Except String ByteArray := do
  let prog := linkedProgramWithAllPrims (ZMod p) {} adv.lowered
  let prepared ← Aiur.Modules.prepare prog adv.entries
  let execution ← prepared.exportExecution
  if p ≥ 2 ^ 64 then
    Aiur.Artifact.packageWide execution p ZMod.val none
  else
    Aiur.Artifact.package execution p ZMod.val none

/-- Serialize a bytecode-only advice package for the selected `FieldTarget`. -/
def compileAdvicePackageForField (target : FieldTarget) (adv : AdviceLinked) :
    Except String ByteArray :=
  match target with
  | .goldilocks => compileAdvicePackage adv
  | .bn254 => compileAdvicePackageForPrime FieldLower.bn254Modulus adv
  | .bls12381 => compileAdvicePackageForPrime FieldLower.bls12381Modulus adv

/-- Result of typed lowering with Phase 2.2d Tier-2 `guess` rewriting enabled. -/
structure TypedLinkedWithGuesses where
  linked : TypedLinked
  advice : Option AdviceLinked
  resolved : List GuessLower.ResolvedGuess
  skipped : List (Src.CId × String)
  manifest : GuessLower.AdviceManifest
  foldedFir : Fir.Program

mutual

private def collectTyEnums (acc : Std.HashSet String) : Aiur.Generic.Ty → Std.HashSet String
  | .field | .param _ => acc
  | .tuple ts => collectTyListEnums acc ts
  | .array t _ | .ptr t => collectTyEnums acc t
  | .named nm ts => collectTyListEnums (acc.insert nm) ts

private def collectTyListEnums (acc : Std.HashSet String) : List Aiur.Generic.Ty → Std.HashSet String
  | [] => acc
  | t :: ts => collectTyListEnums (collectTyEnums acc t) ts

end

private def collectOptTyEnums (acc : Std.HashSet String) : Option Aiur.Generic.Ty → Std.HashSet String
  | none => acc
  | some t => collectTyEnums acc t

private def collectOptTyListEnums (acc : Std.HashSet String) : Option (List Aiur.Generic.Ty) → Std.HashSet String
  | none => acc
  | some ts => collectTyListEnums acc ts

mutual

private def collectPatEnums {α : Type} (acc : Std.HashSet String) : Aiur.Generic.Pattern α → Std.HashSet String
  | .literal _ | .wildcard | .bind _ => acc
  | .global _ t => collectOptTyEnums acc t
  | .load p | .repeat p _ => collectPatEnums acc p
  | .orElse l r _ => collectPatEnums (collectPatEnums acc l) r
  | .tuple ps | .array ps | .record _ ps => collectPatListEnums acc ps
  | .construct t _ ps | .constructAs _ t _ ps => collectPatListEnums (collectTyEnums acc t) ps

private def collectPatListEnums {α : Type} (acc : Std.HashSet String) : List (Aiur.Generic.Pattern α) → Std.HashSet String
  | [] => acc
  | p :: ps => collectPatListEnums (collectPatEnums acc p) ps

end

mutual

private def collectExprEnums {α : Type} (acc : Std.HashSet String) : Aiur.Generic.Expr α → Std.HashSet String
  | .literal _ | .var _ => acc
  | .global _ t => collectOptTyEnums acc t
  | .tuple xs | .array xs | .record _ xs | .update _ xs | .builtin _ xs => collectExprListEnums acc xs
  | .repeat v _ | .index v _ | .slice v _ _ | .member v _ | .project v _ | .store v | .load v | .neg v | .control _ v =>
      collectExprEnums acc v
  | .construct nm ts _ xs => collectExprListEnums (collectOptTyListEnums (acc.insert nm) ts) xs
  | .constructAs _ t _ xs => collectExprListEnums (collectTyEnums acc t) xs
  | .letValue p v b => collectExprEnums (collectExprEnums (collectPatEnums acc p) v) b
  | .hint t k _ => collectExprEnums (collectTyEnums acc t) k
  | .binary _ l r => collectExprEnums (collectExprEnums acc l) r
  | .call _ ts xs => collectExprListEnums (collectOptTyListEnums acc ts) xs
  | .matchValue s arms => collectArmEnums (collectExprEnums acc s) arms

private def collectExprListEnums {α : Type} (acc : Std.HashSet String) : List (Aiur.Generic.Expr α) → Std.HashSet String
  | [] => acc
  | x :: xs => collectExprListEnums (collectExprEnums acc x) xs

private def collectArmEnums {α : Type} (acc : Std.HashSet String) :
    List (Aiur.Generic.Pattern α × Aiur.Generic.Expr α) → Std.HashSet String
  | [] => acc
  | (p, e) :: rest => collectArmEnums (collectExprEnums (collectPatEnums acc p) e) rest

end

/-- Retain only `EnumDecl`s transitively referenced by `fns` (signatures, bodies, or
referenced enum constructor fields), eliminating dead-enum elaboration overhead in
`Aiur.Modules.prepare` (especially for tiny advice programs). -/
private def pruneUnreachableEnums {α : Type} (fns : List (Aiur.Generic.Function α))
    (enums : List Aiur.Generic.EnumDecl) : List Aiur.Generic.EnumDecl := Id.run do
  if enums.isEmpty then return []
  let mut used : Std.HashSet String := {}
  for f in fns do
    for (_, t) in f.params do
      used := collectTyEnums used t
    used := collectTyEnums used f.result
    used := collectExprEnums used f.body
  let mut enumMap : Std.HashMap String Aiur.Generic.EnumDecl := {}
  for e in enums do
    if !enumMap.contains e.name then
      enumMap := enumMap.insert e.name e
  let mut work : List String := used.toList
  for _ in [0:(enums.length + 1)] do
    match work with
    | [] => break
    | nm :: rest =>
      work := rest
      if let some ed := enumMap[nm]? then
        let mut refs : Std.HashSet String := {}
        for c in ed.constructors do
          refs := collectTyListEnums refs c.fields
        for r in refs.toList do
          if !used.contains r then
            used := used.insert r
            work := r :: work
  return enums.filter fun e => used.contains e.name

/-- Typed lowering with Phase 2.2d Tier-2 `guess` rewriting:
1. Seeds `ShapeCert` so checkers receive exact unboxed parameter shapes (`seedGuessShapes`).
2. Runs the certified `foldOversizedNatCmp` pre-pass (for curve prime bounds like `2^384`).
3. Lowers the unmodified program (`lowered0`) and builds the companion `AdviceLinked`
   program exposing every resolved guess subject for zero-hardcoding host advice.
4. Rewrites resolved guess subjects via `GuessLower.applyGuesses` (keeping `isInline := false`
   on every guess wrapper per the Aiur cost law), optionally runs `InlineFuse`,
   `PartialEval`, and `FieldLower`, prunes unreachable functions (e.g. `egcdStep`),
   links, and prepares `Prog::main<i>`. -/
def linkTypedWithGuesses (src : Src.Program) (P : Fir.Program) (i : Nat)
    (sched : Schedule.CircuitSchedule := {})
    (inlineFuse : Bool := false)
    (partialEval : Bool := false)
    (fieldLower : Bool := false)
    (fieldTarget : FieldTarget := .goldilocks)
    (compression : CompressionOptions := {})
    (fuelErase : Bool := true)
    (fuelEraseMin : Nat := FuelErase.depthRowBound)
    (deadFieldErase : Bool := true)
    (constFold : Bool := true)
    (partialEvalTargeted : Bool := false) : Except String TypedLinkedWithGuesses := do
  let resolvedSched := resolveSchedule src P sched
  let feRes : FuelErase.FuelEraseResult :=
    if fuelErase then FuelErase.runFuelErase src P resolvedSched fuelEraseMin false
    else { program := P, plan := .leaf, erasedCount := 0, peelCount := 0, passCount := 0, exact2Pow39 := true }
  let (PDead, deadFieldsErased) :=
    if deadFieldErase then
      DeadFieldErase.runDeadFieldErase feRes.program (protectedIntrinsicFuns resolvedSched)
    else (feRes.program, 0)
  let guessRoots := (GuessLower.guessFunPairs src PDead).flatMap fun (fFid, cFid) => [fFid, cFid]
  let (PPoly, origOf, polyClones) :=
    PolyFunSpecialize.runPolyFunSpecialize PDead (TypedRep.shapeInferConfig src)
      (protectedPolyFuns src PDead resolvedSched)
      (isPolyInd := PolyShapeInfer.isPolyIndOfSrc src)
      (srcSelfRecFields := PolyShapeInfer.ctorSelfRecFieldsOfSrc src)
      (isPolyFun := PolyFunSpecialize.isPolyFunOfSrc src)
      (extraRoots := guessRoots)
  let resolvedSched := propagateScheduleToClones PPoly origOf resolvedSched
  let (PBase0, splitFastpathArms) := SplitFastpath.runSplitFastpath PPoly resolvedSched
  let (PBase, deadJpsErased) := DeadJpErase.eraseProgram PBase0
  let (cert0, shapeAccepted0, shapeDiag) := GuessLower.seedGuessShapesWithDiag src PBase
  let shapeDiag :=
    if deadJpsErased > 0 then s!"{shapeDiag}; dead-jp-erase: erased {deadJpsErased}" else shapeDiag
  let (cert, _) := if shapeAccepted0 then refineUnseenNatFields src PBase cert0 else (cert0, 0)
  let (PWork, shapeAccepted, foldedOk) :=
    if constFold then
      let folded := GuessLower.foldWord64 (GuessLower.foldOversizedNatCmp PBase cert) cert
      let ok := shapeAccepted0 && Fir.Shape.check folded cert
      if ok then (folded, true, true) else (PBase, shapeAccepted0, false)
    else
      (PBase, shapeAccepted0, false)
  let (lowered0, bigNatPlan) ← (BigNatLower.lowerProgramWithBigNat PWork cert resolvedSched fieldLower).mapError fun e =>
    e ++ diagnoseLargeLit src PWork cert shapeAccepted0 foldedOk e
  BigNatWholeProof.requireFragment compression.bigNatProofFragment PWork cert bigNatPlan
  let gl := GuessLower.applyGuesses src PWork lowered0
  let advice ←
    if gl.resolved.isEmpty then pure none
    else do
      let (advLowered0, advEntries) := GuessLower.prepareAdviceProgram lowered0 gl.resolved
      let advRootNames := gl.resolved.map (·.adviceEntry)
      let advFns := InlineFuse.pruneUnreachable advRootNames advLowered0.program.functions
      let advEnums := pruneUnreachableEnums advFns advLowered0.program.enums
      let advLowered : TypedLower.LoweredProgram :=
        { advLowered0 with
          program := { advLowered0.program with
            functions := advFns
            enums := advEnums } }
      let advProgram := linkedProgramWithAllPrims F {} advLowered
      let advPrepared ← Aiur.Modules.prepare advProgram advEntries
      pure (some {
        lowered := advLowered
        program := advProgram
        entries := advEntries
        prepared := advPrepared
      })
  let diagTail :=
    s!" [fuel-erase: erased={feRes.erasedCount}(peel={feRes.peelCount},pass={feRes.passCount}) {feRes.diag}; " ++
    s!"poly-clones={polyClones}; poly-shape: {shapeDiag}; big-nat: vars={bigNatPlan.bigVars.size},rets={bigNatPlan.bigRets.size},fields={bigNatPlan.bigDataFields.size}]"
  let loweredPre ← applyTypedOptsChecked src PWork i resolvedSched gl.lowered
    inlineFuse partialEval fieldLower fieldTarget (!gl.resolved.isEmpty) compression diagTail partialEvalTargeted
  let lowered : TypedLower.LoweredProgram :=
    { loweredPre with
      program := { loweredPre.program with
        enums := pruneUnreachableEnums loweredPre.program.functions loweredPre.program.enums } }
  let aliasSpec ← CompressionIntrinsics.aliasEntry lowered.program i
    compression.entryName compression.assertOk
  let entry := aliasSpec.entry
  let aliasSpec? := if aliasSpec.hasWrapper then some aliasSpec else none
  let program := linkedProgramWithAllPrims F
    (compression.toLinkConfig aliasSpec?) lowered
  let exportRep := lowered.exportReps[i]?.getD .obj
  let prepared ← Aiur.Modules.prepare program [entry]
  let resolvedGroups := propagateGroupsToLiftedJps src PWork resolvedSched lowered.program.functions
  let linked : TypedLinked := {
    lowered, shapeAccepted, program, entry, exportRep, prepared
    resolvedGroups
    aliasSpec?
    fuelErase := feRes
    deadFieldsErased
    deadJpsErased
    splitFastpathArms
    bigNatPlan
    firWork := PWork
    shapeDiag
  }
  return {
    linked, advice, resolved := gl.resolved, skipped := gl.skipped
    manifest := gl.manifest, foldedFir := PWork
  }

/-- `IO` twin of `linkTypedWithGuesses` that emits per-stage wall-clock timing lines
so slow passes are immediately pinpointed during CLI compilation. -/
def linkTypedWithGuessesIO (src : Src.Program) (P : Fir.Program) (i : Nat)
    (sched : Schedule.CircuitSchedule := {})
    (inlineFuse : Bool := false)
    (partialEval : Bool := false)
    (fieldLower : Bool := false)
    (fieldTarget : FieldTarget := .goldilocks)
    (compression : CompressionOptions := {})
    (fuelErase : Bool := true)
    (fuelEraseMin : Nat := FuelErase.depthRowBound)
    (deadFieldErase : Bool := true)
    (constFold : Bool := true)
    (partialEvalTargeted : Bool := false) : IO TypedLinkedWithGuesses := do
  let logStage (msg : String) : IO Unit := do
    IO.println msg
    (← IO.getStdout).flush
  let t0 ← IO.monoMsNow
  let resolvedSched := resolveSchedule src P sched
  let feRes : FuelErase.FuelEraseResult :=
    if fuelErase then FuelErase.runFuelErase src P resolvedSched fuelEraseMin false
    else { program := P, plan := .leaf, erasedCount := 0, peelCount := 0, passCount := 0, exact2Pow39 := true }
  let t1 ← IO.monoMsNow
  logStage s!"  stage fuel-erase: {t1 - t0} ms (erased={feRes.erasedCount}, peel={feRes.peelCount}, pass={feRes.passCount})"
  let (PDead, deadFieldsErased) :=
    if deadFieldErase then
      DeadFieldErase.runDeadFieldErase feRes.program (protectedIntrinsicFuns resolvedSched)
    else (feRes.program, 0)
  let guessRoots := (GuessLower.guessFunPairs src PDead).flatMap fun (fFid, cFid) => [fFid, cFid]
  let (PPoly, origOf, polyClones) :=
    PolyFunSpecialize.runPolyFunSpecialize PDead (TypedRep.shapeInferConfig src)
      (protectedPolyFuns src PDead resolvedSched)
      (isPolyInd := PolyShapeInfer.isPolyIndOfSrc src)
      (srcSelfRecFields := PolyShapeInfer.ctorSelfRecFieldsOfSrc src)
      (isPolyFun := PolyFunSpecialize.isPolyFunOfSrc src)
      (extraRoots := guessRoots)
  let resolvedSched := propagateScheduleToClones PPoly origOf resolvedSched
  let (PBase0, splitFastpathArms) := SplitFastpath.runSplitFastpath PPoly resolvedSched
  let (PBase, deadJpsErased) := DeadJpErase.eraseProgram PBase0
  let t2 ← IO.monoMsNow
  logStage s!"  stage dead-field+split+poly-spec+dead-jp: {t2 - t1} ms (dead={deadFieldsErased}, split={splitFastpathArms}, polyClones={polyClones}, deadJps={deadJpsErased})"
  let (cert0, shapeAccepted0, shapeDiag) := GuessLower.seedGuessShapesWithDiag src PBase
  let shapeDiag :=
    if deadJpsErased > 0 then s!"{shapeDiag}; dead-jp-erase: erased {deadJpsErased}" else shapeDiag
  let (cert, unseenNatRefined) := if shapeAccepted0 then refineUnseenNatFields src PBase cert0 else (cert0, 0)
  let (PWork, shapeAccepted, foldedOk) :=
    if constFold then
      let folded := GuessLower.foldWord64 (GuessLower.foldOversizedNatCmp PBase cert) cert
      let ok := shapeAccepted0 && Fir.Shape.check folded cert
      if ok then (folded, true, true) else (PBase, shapeAccepted0, false)
    else
      (PBase, shapeAccepted0, false)
  let t3 ← IO.monoMsNow
  logStage s!"  stage poly-shape+fold: {t3 - t2} ms (accepted={shapeAccepted}, datas={cert.datas.length}, unseenNat={unseenNatRefined})"
  let (lowered0, bigNatPlan) ← IO.ofExcept <|
    (BigNatLower.lowerProgramWithBigNat PWork cert resolvedSched fieldLower).mapError fun e =>
      e ++ diagnoseLargeLit src PWork cert shapeAccepted0 foldedOk e
  IO.ofExcept (BigNatWholeProof.requireFragment compression.bigNatProofFragment PWork cert bigNatPlan)
  let t4 ← IO.monoMsNow
  let ptrEqWrapCount := (lowered0.program.functions.filter (·.name.endsWith "_slow")).length
  logStage s!"  stage big-nat-lower: {t4 - t3} ms (fns={lowered0.program.functions.length}, enums={lowered0.program.enums.length}, ptrEqWraps={ptrEqWrapCount})"
  let labelFirFun (fid : Fir.FunId) : String :=
    match PWork.fun? fid with
    | none => s!"f{fid}"
    | some fd =>
      let grp := (resolvedSched.forFun fid (funGroupAddress? src fd)).group.getD "-"
      let addrHex := match funGroupAddress? src fd with
        | some a => ((toString a).take 12).toString
        | none => "-"
      s!"f{fid}[{grp},{addrHex}]"
  let diagFeat := TypedRep.scanFeatures PWork
  let diagFast := BigNatLower.buildFastRepEnv PWork cert diagFeat
  let diagRepDataId (s : IxCC.Shape.Shape) : Option Nat :=
    match diagFast.repOf s with | .data d => some d | _ => none
  let diagRepEnumId (s : IxCC.Shape.Shape) : Option IxCC.Src.CId :=
    match diagFast.repOf s with | .enum ind => some ind | _ => none
  let ptrDiag := PtrEqReflect.diagnosePtrEqSummary PWork cert resolvedSched
    diagFast.isPtrData diagRepDataId diagRepEnumId labelFirFun
  logStage s!"  ptr-eq-diag: {ptrDiag}"
  let anyParamFns : List String := PWork.funList.filterMap fun ((fid, fd) : Fir.FunId × Fir.Fun) =>
    let fsh := cert.fn fid
    let anys := fd.params.filter fun p => fsh.var p.1 == .any
    if anys.isEmpty then none else some s!"{labelFirFun fid}({anys.length}/{fd.params.length})"
  if !anyParamFns.isEmpty then
    logStage s!"  any-param-fns: [{", ".intercalate (anyParamFns.take 12)}]"
  if let some dumpPath ← IO.getEnv "IXCC_DUMP_FIR_DIAG" then
    let mut lines : Array String := #["fid\taddr\tgroup\tparams\tany_params\tpoly_size\tbase_size\twork_size\tin_line\tgkey"]
    for ((fid, fd) : Fir.FunId × Fir.Fun) in PWork.funList do
      let fsh := cert.fn fid
      let anyCnt := (fd.params.filter fun p => fsh.var p.1 == .any).length
      let grp := (resolvedSched.forFun fid (funGroupAddress? src fd)).group.getD "-"
      let addrHex := match funGroupAddress? src fd with
        | some a => toString a
        | none => "-"
      let polySz := match PPoly.fun? fid with | some f => f.body.size | none => 0
      let baseSz := match PBase.fun? fid with | some f => f.body.size | none => 0
      let isInl := TypedRep.shouldInlineFun PWork resolvedSched fid fd
      lines := lines.push s!"f{fid}\t{addrHex}\t{grp}\t{fd.params.length}\t{anyCnt}\t{polySz}\t{baseSz}\t{fd.body.size}\t{isInl}\t{reprStr fd.key}"
    IO.FS.writeFile dumpPath ("\n".intercalate lines.toList ++ "\n")
    logStage s!"  fir-diag: wrote {lines.size - 1} fns to {dumpPath}"
  let gl := GuessLower.applyGuesses src PWork lowered0
  let advice ←
    if gl.resolved.isEmpty then pure none
    else do
      let (advLowered0, advEntries) := GuessLower.prepareAdviceProgram lowered0 gl.resolved
      let advRootNames := gl.resolved.map (·.adviceEntry)
      let advFns := InlineFuse.pruneUnreachable advRootNames advLowered0.program.functions
      let advEnums := pruneUnreachableEnums advFns advLowered0.program.enums
      let advLowered : TypedLower.LoweredProgram :=
        { advLowered0 with
          program := { advLowered0.program with
            functions := advFns
            enums := advEnums } }
      let advProgram := linkedProgramWithAllPrims F {} advLowered
      let advPrepared ← IO.ofExcept (Aiur.Modules.prepare advProgram advEntries)
      pure (some {
        lowered := advLowered
        program := advProgram
        entries := advEntries
        prepared := advPrepared
      })
  let t5 ← IO.monoMsNow
  let advStat := match advice with
    | some a => s!", advFns={a.lowered.program.functions.length}, advEnums={a.lowered.program.enums.length}"
    | none => ""
  logStage s!"  stage guess+advice: {t5 - t4} ms (resolved={gl.resolved.length}, skipped={gl.skipped.length}{advStat})"
  let diagTail :=
    s!" [fuel-erase: erased={feRes.erasedCount}(peel={feRes.peelCount},pass={feRes.passCount}) {feRes.diag}; " ++
    s!"poly-clones={polyClones}; poly-shape: {shapeDiag}; big-nat: vars={bigNatPlan.bigVars.size},rets={bigNatPlan.bigRets.size},fields={bigNatPlan.bigDataFields.size}]"
  let loweredPre ← IO.ofExcept <| applyTypedOptsChecked src PWork i resolvedSched gl.lowered
    inlineFuse partialEval fieldLower fieldTarget (!gl.resolved.isEmpty) compression diagTail partialEvalTargeted
  let lowered : TypedLower.LoweredProgram :=
    { loweredPre with
      program := { loweredPre.program with
        enums := pruneUnreachableEnums loweredPre.program.functions loweredPre.program.enums } }
  let t6 ← IO.monoMsNow
  logStage s!"  stage opts: {t6 - t5} ms (fns={lowered.program.functions.length}, enums={lowered.program.enums.length})"
  let aliasSpec ← IO.ofExcept <| CompressionIntrinsics.aliasEntry lowered.program i
    compression.entryName compression.assertOk
  let entry := aliasSpec.entry
  let aliasSpec? := if aliasSpec.hasWrapper then some aliasSpec else none
  let program := linkedProgramWithAllPrims F
    (compression.toLinkConfig aliasSpec?) lowered
  let exportRep := lowered.exportReps[i]?.getD .obj
  let prepared ← IO.ofExcept (Aiur.Modules.prepare program [entry])
  let t7 ← IO.monoMsNow
  logStage s!"  stage aiur-prepare: {t7 - t6} ms"
  let resolvedGroups := propagateGroupsToLiftedJps src PWork resolvedSched lowered.program.functions
  let linked : TypedLinked := {
    lowered, shapeAccepted, program, entry, exportRep, prepared
    resolvedGroups
    aliasSpec?
    fuelErase := feRes
    deadFieldsErased
    deadJpsErased
    splitFastpathArms
    bigNatPlan
    firWork := PWork
    shapeDiag
  }
  return {
    linked, advice, resolved := gl.resolved, skipped := gl.skipped
    manifest := gl.manifest, foldedFir := PWork
  }

/-- Evaluate a guess-lowered typed entry on `Nat` inputs via Formal Aiur's fuelled evaluator,
answering `"ixcc.guess.<fn>"` channels automatically via `Hints.dispatcherWithAdvice`. -/
def typedAiurRunWithAdvice (P : Fir.Program) (l : TypedLinked)
    (advice : Option AdviceLinked) (args : List Nat) (fuel : Nat := 100000000) :
    Except String (Aiur.SourceValue F × Option Sem.Obs) := do
  let advicePair := advice.map fun a => (⟨a.program, a.prepared⟩ : Σ p : Aiur.Modules.Program F, Aiur.Modules.Prepared p)
  let hints := l.prepared.environment.source.checkedHints
    (Hints.dispatcherWithAdvice (fun (x : F) => x.val) advicePair)
  let (value, heap) ← l.prepared.run l.entry (args.map fun n => .field (n : F)) fuel hints
  let feat := TypedRep.scanFeatures P
  let topRep : BigNatLower.BigRep :=
    match l.exportRep, P.exports[0]? with
    | .nat _, some fid => if l.bigNatPlan.isBigRet fid then .bigNat else .base l.exportRep
    | _, _ => .base l.exportRep
  let obs :=
    if l.aliasSpec?.any (·.assertOk) && value == .tuple [] then
      some (.nat 1)
    else
      typedReadbackBigP P l.lowered.cert feat l.bigNatPlan heap 10000 topRep value
  return (value, obs)

end IxCC.AiurBackend.Driver
