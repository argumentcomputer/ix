import IxCC.Recheck.Cert
import IxCC.Recheck.Err
import IxCC.Src.Recheck
import IxCC.Lam.Erase
import IxCC.Cfg.Lower
import IxCC.Rt.Backend
import IxCC.Rt.Readback
import IxCC.Recheck.Readback
import IxCC.Recheck.Declared
import IxCC.Anf.Pipeline.Closures

/-! # `Recheck.run`: the compiler's checked path

`run cfg P c` (D17) takes a
`Src.Program` as ingress left it (constants, roots and pinned identities,
no table) and a certificate, and re-runs every pass on the certificate's
decisions, validating what the producer searched for:

```text
P ─Table.ofCert (V)→ ─install + Relevance.check + checkCanonical (V)→ ─Lazify (P)→ ─Lam.erase (P)→ Lam
  ─Anf.Pipeline.run c.mid (P: P1, then P2/P3/P4/prune on the certificate's decisions)→
  ─Anf.Pipeline.closures (P: unchanged, or the roots' entries and P8)→ Anf
  ─Fir.lower (P)→ ─Own.immortal (P)→ ─Cfg.lower (P)→ Cfg ─roots (≤ 5 parameters)→
  ─switches (check)→ ─Rt.lower (P, with edge splitting)→ Lir ─Select.selectFor cfg.isa (P)→ Xv
  ─Validate.program c.alloc (V)→ ─Alloc.applyProgram→ Xl
  ─Backend.emit: FrameLayout.check c.frames (V), stacking emission, tunnelling (P),
    Order.check c.order (V), linearisation (P), Program.check, E1, E2, ELF→ object
```

No search runs here: the annotator, `Table.build`, `Admit`, the middle end's
oracles, linear scan and the layout oracles are `produce`'s. A certificate
that a validator refuses is a rejection naming its stage and code. For one it
accepts, the passes' theorems (which quantify over the certificate) relate
the object to SrcEval on the checked source `a.src` that the certificate's
table and annotation produce, up to that source going wrong; no theorem
relates `a.src` semantically to `P` (open item S6 in `IxCC/docs/certification-design.md`), so
nothing proves that two accepted certificates give code that agrees. `Recheck.sound` is stated
of this function.

**Kernel style.** `runLir` is the front half, up to the lowered Lir program
(what the front theorem, `Recheck.front_refines`, is stated of);
`runTyped` is `run` up to the laid-out typed x86 program (`runLir`, then
everything before `Backend.finish`); `run` adds `Backend.finish`: the typed
program's check, E1 encoding, E2's stream check and the ELF writer with its
validator, each by its kernel-evaluable twin proved equal to the original
(`Program.checkK`, `Stream.encodeK`, `ELF.writeCheckedK`). The whole path is
written in kernel-evaluable style (persistent `NatMap`s, lists, structural recursion or fuel), and `decide +kernel`
evaluates both functions on the K1 artifacts (`IxCCTests.Recheck.Kernel`): `run`'s
object bytes equal the native run's. Decoded Ixon v5 `Definition.asserts`
(`@[no_rc]`, `@[no_alloc]`, `@[bounded_stack]`) are enforced over the checked
artifacts and frame layouts via `Recheck.DefAsserts.{checkWithReading,
checkRcWithReading, runWithReading, runRcWithReading}` across `Cli.checkText`,
`Recheck.compileInput`, `Recheck.compileInputWithContracts`,
`RcReplay.{produce, produceImmortal, producePlain}`, and `CompileClaim`. -/

namespace IxCC.Recheck

open IxCC.Src (CId)

/-- A root as the object exports it. -/
structure Root where
  /-- The name the configuration gave it (`root<i>` if none). -/
  name : String
  /-- The source constant and its address. -/
  const : CId
  addr : Ixon.Address
  /-- Its Lir function and exported symbol (`cx_<name>`). -/
  fn : Lir.FunId
  symbol : String
  /-- Parameters the entry wrapper passes (all tagged `Nat`s). -/
  params : Nat
  /-- The result's readback type: Nat/Bool or a supported bounded ground
  first-order constructor signature; none for unsupported layouts. -/
  ty : Option (Rt.Sig × Rt.FoTy)
  deriving Inhabited

/-- The text forms of a root's result type and signature (`Rt.FoTy.encode`,
`Rt.Sig.encode`; `ixcc compile --signatures` prints them as `type` and `sig`),
for reading its results back outside the compiler. -/
def Root.driverType (r : Root) : Option (String × String) :=
  r.ty.map fun (sig, ty) => (ty.encode, sig.encode)

/-- What `run` made: every level, for tests, dumps and reports. -/
structure Artifact where
  /-- The program with its table and installed annotation. -/
  src : Src.Program
  checked : Src.Relevance.Checked
  lam : Lam.Program
  anf : Anf.Program
  fir : Fir.Program
  own : Own.Program
  cfg : Cfg.Program
  lowered : Rt.Lowered
  xv : Xv.VProgram
  xl : Xv.LProgram
  backend : Backend.Artifact
  roots : List Root

/-- The ELF object. -/
def Artifact.object (a : Artifact) : ByteArray := a.backend.object

/-- The ELF object's bytes as a list: what a kernel evaluation of `run`
states (`(run cfg P c).map Artifact.bytes = .ok bytes`). -/
def Artifact.bytes (a : Artifact) : List UInt8 := a.object.data.toList

/-! ## Roots -/

/-- The original scalar root classification, preserved for Nat/Bool callers.
`rootTy` additionally discovers supported ground constructor signatures. -/
def resultTy (p : Src.Program) (c : CId) : Option Rt.FoTy :=
  match p.decl? c with
  | some d =>
    match (Src.Term.pis d.type).2 with
    | .const r [] =>
      if some r == p.known.nat then some .nat
      else if some r == p.known.bool then some (.ind 0) else none
    | _ => none
  | none => none

/-- The readback signature of `Bool` results: inductive 0 with the
program's constructor tags for `false` and `true`. -/
def boolSig (C : Cfg.Program) : Rt.Sig :=
  let tagOf := fun (k : Option Key.CtorKey) => (k.bind (Fir.CtorInfo.ofKey C.ctors)).map (·.tag)
  let n := match tagOf C.known.boolFalse, tagOf C.known.boolTrue with
    | some f, some t => max f t + 1
    | _, _ => 2
  { inds := [List.replicate n []] }

/-- A root's parameter count at Cfg (its entry block's parameters). -/
def cfgParams (C : Cfg.Program) (f : Fir.FunId) : Nat :=
  ((C.fun? f).map (·.params.length)).getD 0

/-- A root's readback type: the original Nat/Bool route, then bounded generic
ground first-order discovery. Unsupported layouts have no readback type. -/
def rootTy (p : Src.Program) (C : Cfg.Program) (c : CId) : Option (Rt.Sig × Rt.FoTy) :=
  match resultTy p c with
  | some .nat => some ({}, Rt.FoTy.nat)
  | some t => some (boolSig C, t)
  | none => (Readback.discover p C c).toOption

/-- Total structural lookup in a root-name list (avoids `GetElem?` / `List.get!Internal`). -/
private def nameAt : List String → Nat → Option String
  | [], _ => none
  | s :: _, 0 => some s
  | _ :: rest, i + 1 => nameAt rest i

/-- The roots: Src's roots, Cfg's exports and Rt's symbols correspond by
position (erasure keeps the Src root order, Anf and Fir keep Lam's). -/
def rootsOf (cfg : Config) (p : Src.Program) (C : Cfg.Program) (l : Rt.Lowered) :
    List (Nat × (Ixon.Address × CId) × Fir.FunId × (Lir.FunId × String)) → List Root
  | [] => []
  | (i, (addr, c), f, (fn, symbol)) :: rest =>
    { name := (nameAt cfg.names i).getD s!"root{i}", const := c, addr, fn, symbol, params := cfgParams C f
      ty := rootTy p C c } ::
      rootsOf cfg p C l rest

/-- A root with more parameters than the wrapper passes: declined
before lowering, with its own code. -/
def checkParams (cfg : Config) (C : Cfg.Program) : List (Nat × Fir.FunId) → Except Err Unit
  | [] => pure ()
  | (i, f) :: rest =>
    let n := cfgParams C f
    if n > maxParams then
      .error { stage := .rt, code := "rt.params"
               message := s!"root {(cfg.names[i]?).getD s!"root{i}"} takes {n} parameters; \
                 the entry wrapper passes at most {maxParams}" }
    else checkParams cfg C rest

/-- A root whose caller would have to pass a closure (`fnParam?`: a relevant
declared parameter of function type) is refused before an object is made,
with its own code: a closure cannot cross a program boundary, so the root
has no meaningful caller. The roots are named by `names` where given, else
by position. Producer-side (`produceClosures`, `ixcc compile`): the recheck
path does not run it, and every compile claim refuses such a root anyway
(`CompileClaim.rootParamsAllNat_of_fnParam`). -/
def checkFnParams (names : List String) (src : Src.Program) : Except Err Unit :=
  go 0 src.roots
where
  go : Nat → List (Ixon.Address × CId) → Except Err Unit
    | _, [] => pure ()
    | i, (_, c) :: rest =>
      match fnParam? src c with
      | some j =>
        .error { stage := .rt, code := "rt.fnparam"
                 message := s!"root {(names[i]?).getD s!"root{i}"} takes a function as parameter {j + 1} of \
                   {((declaredParams src c).getD 0)}: a closure cannot cross a program boundary (callers pass \
                   words, never a closure), so the root has no meaningful caller" }
      | none => go (i + 1) rest

/-- `Fir.lower` keeps a call in tail position as a tail call only within the
internal convention's argument registers, the most arguments the allocation
validator accepts on a tail call (`Xv.Validate`, `convention`); past them it
is a call and a return (`Fir.Lower.tailCall`). -/
theorem maxTailArgs_eq : Fir.Lower.maxTailArgs = Xv.Xl.nArgRegs := rfl

/-- A symbol two exports share, if any (the first export's, in order):
`Backend.sharedSymbol?`, the check `Backend.emit` runs. -/
def sharedSymbol? (es : List Xv.Stacking.Export) : Option String := Backend.sharedSymbol? es

/-- Every export has its own symbol. `Backend.finish` lists the
further exports without the entry symbol, so an export sharing the entry's
symbol would be dropped and its symbol would run `main`'s wrapper;
`Rt.symbolOf` replaces characters, so distinct root names can share a
symbol. Declined with `stacking.symbols`, as `Backend.emit` declines with
`Backend.Error.symbols`. -/
def checkSymbols (exports : List Xv.Stacking.Export) : Except Err Unit :=
  match sharedSymbol? exports with
  | none => pure ()
  | some s => .error { stage := .stacking, code := "stacking.symbols", message := s!"two exports share the symbol {s}" }

/-! ## The passes -/

/-- Validate middle-end certificate bounds (shrink rounds/params, inline sites, step count). -/
def checkMidStep : Anf.Pipeline.Step → Bool
  | .shrink c => Anf.Shrink.checkCert c
  | .inline r => Anf.Inline.checkCert r
  | .specialize c => c.decisions.length ≤ 64 && c.decisions.all (fun d => d.mask.length ≤ 64)
  | .prune => true

def checkMidCert (m : Anf.Pipeline.Cert) : Except Err Unit :=
  let postOk := match m.post with
    | none => true
    | some pc => Anf.Pipeline.checkPostCert pc
  if !m.shrink.checkCert || m.steps.length > 64 || !m.steps.all checkMidStep || !postOk then
    .error { stage := .anf, code := "anf.replay", message := "middle-end certificate exceeds resource bounds" }
  else
    .ok ()

/-- Runtime terms named at most once, of constants of the program (`seen`
maps a constant to the terms of it passed: 0 its value, 1 its `eqn` body,
`j + 2` its rule `j`). A loop. -/
def termKeysDistinct (size : Nat) : List (Src.TermKey × List Src.Relevance.Tag) →
    Src.NatMap Src.NatSet → Bool
  | [], _ => true
  | (k, _) :: rest, seen =>
    let (c, s) := match k with
      | .value c => (c, 0)
      | .eqn c => (c, 1)
      | .rule c j => (c, j + 2)
    let terms := (seen.get? c).getD .leaf
    decide (c < size) && !terms.contains s &&
      termKeysDistinct size rest (seen.insert c (terms.insert s))

/-- The annotation's records name constants of the program, and its node
tags name each runtime term at most once: so installing the tags walks each
term of the program at most once. -/
def relevanceKeysOk (size : Nat) (a : Src.Relevance.Ann) : Bool :=
  a.consts.toList.all (·.1 < size) && a.ctors.toList.all (·.1 < size) &&
    termKeysDistinct size a.nodes .leaf

/-- No node of the annotation is the value of a theorem ingress read by its
statement (`Program.byStatement`): that value is `Src.Term.unreadProof`, not
the theorem's proof, and is never a runtime term. -/
def byStatementUntouched (P : Src.Program) (a : Src.Relevance.Ann) : Bool :=
  a.nodes.all fun (k, _) => match k with
    | .value c => !P.byStatement.contains c
    | _ => true

/-- The annotation in proportion to the program (`relevanceKeysOk`), before
installation reads it, and naming no value of a theorem read by its statement
(`byStatementUntouched`). (The table's columns are checked first thing in
`Table.ofCert`, `TableCert.keysOk`, and the middle end's steps by
`checkMidCert`.) -/
def checkRelevanceKeys (P : Src.Program) (a : Src.Relevance.Ann) : Except Err Unit :=
  if !relevanceKeysOk P.size a then
    .error { stage := .relevance, code := "relevance-S1",
             message := "the annotation names a constant outside the program, or a runtime term twice" }
  else if !byStatementUntouched P a then
    .error { stage := .relevance, code := "relevance-S1",
             message := "the annotation names the value of a theorem read by its statement" }
  else .ok ()

/-- Whether the source terms in `todo` (each paired with its level) nest at
most `depth` levels, visiting at most `fuel` nodes. Counted as trees: a term
shared in memory is visited, and its depth counted, at each use. A tail call
over the worklist, so it is safe on any depth. -/
def srcWithin (depth : Nat) : Nat → List (Src.Term × Nat) → Bool
  | 0, _ => false
  | _, [] => true
  | fuel + 1, (t, d) :: todo =>
    if d > depth then false
    else
      match t with
      | .app f a _ _ => srcWithin depth fuel ((f, d + 1) :: (a, d + 1) :: todo)
      | .lam _ dom b | .pi _ dom b => srcWithin depth fuel ((dom, d + 1) :: (b, d + 1) :: todo)
      | .letE _ _ _ ty v b => srcWithin depth fuel ((ty, d + 1) :: (v, d + 1) :: (b, d + 1) :: todo)
      | .proj _ _ e => srcWithin depth fuel ((e, d + 1) :: todo)
      | .var _ | .sort _ | .const .. | .natLit _ | .strLit _ => srcWithin depth fuel todo

/-- Nodes `checkSrc` visits at most, counting shared terms at each use: eight
times the most a committed program has (32,360,755, measured by
`tests-corpus`). It also bounds the front end's and erasure's walks over the
program's terms, which count them the same way: on a share-DAG program of
about 10⁸ such nodes the recheck path's front end takes about 6 s and 4.3 GB
before it refuses an empty certificate, and `checkSrc` refuses one of about
5·10⁸ in 4.3 s. -/
def maxSrcVisits : Nat := 1 <<< 28

/-- The terms `checkSrc` bounds for one declaration: a theorem's statement, and
its proof as stored (each entry of its table and its root, a `ref` counted as a
leaf: `STerm.expand .leaf`), which nothing walks expanded; every other
declaration's terms (`Table.declTerms`). -/
def srcTerms : Src.Decl → List Src.Term
  | .thm _ _ t s => t :: (s.root :: s.entries).map (·.expand .leaf)
  | d => Src.Table.declTerms d

/-- Refuse a program whose terms nest deeper than `Src.maxTermDepth` or hold
more than `maxSrcVisits` nodes counted as trees (`srcTerms`). Ingress bounds every term's
depth (reused shares included, `Src.Ingress.convH`); the recheck path
(`run` and the program-level verifiers built on it) assumes its program came
from ingress, and a host that builds a `Src.Program` some other way runs this
first. It is not run on the recheck path itself: evaluated in the kernel
(`IxCCTests.Recheck.Kernel*`) it costs about 0.2 ms per tree node. -/
def checkSrc (P : Src.Program) : Except Err Unit :=
  let terms := (List.range P.size).flatMap fun c => match P.decl? c with
    | some d => (srcTerms d).map (·, 1)
    | none => []
  if srcWithin Src.maxTermDepth maxSrcVisits terms then .ok ()
  else .error { stage := .ingress, code := "ingress.size",
                message := "a term nests too deep or the program's terms are too large" }

/-- The front end on the certificate: the table, the annotation, `Lazify`. -/
def front (cfg : Config) (P : Src.Program) (c : Cert) :
    Except Err (Src.Program × Src.Relevance.Checked) := do
  checkMidCert c.mid
  let table ← (Src.Table.ofCert cfg.table P c.table).mapError fun msg =>
    { stage := .table, code := "table.entry", message := msg }
  checkRelevanceKeys P c.relevance
  match Src.Recheck.annotation { P with table } c.relevance with
  | .ok r => pure r
  | .error (.install msg) => throw { stage := .relevance, code := "relevance-S1", message := msg }
  | .error (.relevance errs) =>
    let p := { P with table }
    let first := errs[0]?.map (·.rule) |>.getD "S1"
    throw { stage := .relevance, code := s!"relevance-{first}"
            message := "; ".intercalate (errs.toList.take 8 |>.map (·.render p)) }
  | .error (.table msg) => throw { stage := .table, code := "table.entry", message := msg }

/-- The closures step (`Anf.Pipeline.closures`) on the middle end's program
`pre`, at the source roots' declared counts (`declaredCounts`; a root with no
declaration is refused, `anf.entry`). The producer calls it too. -/
def closuresOf (src : Src.Program) (pre : Anf.Program)
    (post : Option Anf.Pipeline.PostCert := none) (cap : Nat := Anf.maxBackWork) :
    Except Err Anf.Program :=
  match declaredCounts src with
  | none => throw { stage := .anf, code := "anf.entry", message := "a root has no declaration" }
  | some decl => (Anf.Pipeline.closures decl pre post cap).mapError Err.ofClosures

/-- Lam to the Anf program Fir lowers: the certificate's middle end
(`Anf.Pipeline.run`), then the closures step at the source roots' declared
counts (`closuresOf`). Every definition that replays the middle end calls it. -/
def anfOf (c : Cert) (src : Src.Program) (lam : Lam.Program) (cap : Nat := Anf.maxBackWork) :
    Except Err Anf.Program := do
  let pre ← (Anf.Pipeline.run c.mid lam cap).mapError fun msg =>
    { stage := .anf, code := "anf.replay", message := msg }
  closuresOf src pre c.mid.post cap

/-- The producers' closures step (untrusted, as the rest of the producer): the
step on the schedule's last program, as the replay runs it, and the
schedule's stages with the step's output last when it changed the program.
Every producer calls it, so it first refuses a root whose caller would pass a
closure (`checkFnParams`, `rt.fnparam`). -/
def produceClosures (src : Src.Program) (trace : Anf.Pipeline.Trace)
    (cap : Nat := Anf.maxBackWork) :
    Except Err (Anf.Program × List (String × Anf.Program)) := do
  checkFnParams [] src
  let pre := ((trace.stages.getLast?).map (·.2)).getD default
  let decl ← match declaredCounts src with
    | none => throw { stage := .anf, code := "anf.entry", message := "a root has no declaration" }
    | some d => pure d
  if Anf.Pipeline.plain decl pre then
    pure (pre, trace.stages)
  else
    let anf ← match trace.postOut, trace.cert.post with
      | some Qout, some pc =>
        if Anf.Pipeline.rootsAgree decl pre && pre.size == pc.baseSize then
          if Anf.firstOrder Qout then
            (Anf.Pipeline.checkGlobalNodes Qout cap).mapError Err.ofClosures
          else throw { stage := .anf, code := "anf.post", message := "residual closure" }
        else closuresOf src pre trace.cert.post cap
      | _, _ => closuresOf src pre trace.cert.post cap
    pure (anf, trace.stages ++ [("P8", anf)])

/-- Lam through Cfg on the certificate's middle-end decisions. -/
def middle (c : Cert) (src : Src.Program) (lam : Lam.Program) (cap : Nat := Anf.maxBackWork) :
    Except Err (Anf.Program × Fir.Program × Own.Program × Cfg.Program) := do
  let anf ← anfOf c src lam cap
  let fir ← (Fir.lower anf).mapError Err.ofFir
  let own := Own.immortal fir
  pure (anf, fir, own, Cfg.lower own)

/-- The allocation and stacking environment effective when replaying certificate `c`
under `cfg`: keeps `cfg.env`'s clobber sets and applies `c.allowRbp`. -/
def replayEnv (cfg : Config) (c : Cert) : Xv.Xl.Env :=
  { cfg.env with allowRbp := c.allowRbp }

/-- The backend configuration: `Rt.Lowered.config` with the certificate's
layouts, order, and `allowRbp` setting. -/
def backendConfig (cfg : Config) (l : Rt.Lowered) (root : Ixon.Address) (c : Cert) : Backend.Config :=
  { l.config (cfg.provenance.getD (defaultProvenance root)) with
    layouts := some c.frames, order := some c.order, env := replayEnv cfg c }

/-- Total `Backend.Error → Err` conversion without `Repr` / `Std.Format.pretty`. -/
private def ofBackendClean : Backend.Error → Err
  | .select why => { stage := .select, code := "select", message := why }
  | .alloc why => { stage := .alloc, code := "alloc", message := why }
  | .stacking e =>
    let msg := match e with
      | .layouts expected given => s!"stacking: {given} frame layouts for {expected} functions"
      | .layout fn => s!"stacking: the frame layout of function {fn} fails its check"
      | .func fn why => s!"stacking: function {fn}: {why}"
      | .export fn why => s!"stacking: the wrapper of function {fn}: {why}"
      | .noEntry => "stacking: main is not a SysV export"
      | .tooLarge blocks => s!"stacking: program has too many blocks ({blocks})"
      | .clobbers fn _ => s!"stacking: function {fn} clobbers undeclared registers"
      | .malformed => "stacking: emitted typed program is malformed"
      | .arity fn => s!"stacking: arity mismatch in function {fn}"
    { stage := .stacking, code := stackingCode e, message := msg }
  | .layout why => { stage := .layout, code := "layout.order", message := why }
  | .check e =>
    let msg := match e with
      | .malformedControl => "malformedControl"
      | .malformedInstruction => "malformedInstruction"
    { stage := .x86, code := "x86.check", message := msg }
  | .stream e =>
    let msg := match e with
      | .encoder _ => "encoder error"
      | .invalidStream => "invalidStream"
    { stage := .x86, code := "x86.stream", message := msg }
  | .elf e =>
    let msg := match e with
      | .writer _ => "elf writer error"
      | .invalidObject => "invalidObject"
    { stage := .elf, code := "elf.check", message := msg }
  | .symbols s => { stage := .stacking, code := "stacking.symbols", message := s!"two exports share the symbol {s}" }

/-- Lir to the laid-out typed program: selection, the allocation
certificate, stacking and layout with the certificate's layouts and order. -/
def backTyped (cfg : Config) (l : Rt.Lowered) (root : Ixon.Address) (c : Cert) :
    Except Err (Xv.VProgram × Xv.LProgram × Xv.Stacking.Stacked × X86.Program ×
      List (String × X86.BlockId)) := do
  let xv ← (Xv.Select.selectFor cfg.isa l.program).mapError Err.ofSelect
  (Xv.Validate.program (replayEnv cfg c) xv c.alloc).mapError Err.ofValidate
  let xl ← (Xv.Alloc.applyProgram xv c.alloc).mapError fun msg =>
    { stage := .alloc, code := "alloc.apply", message := msg }
  let (stacked, program, exports) ← (Backend.lay xl (backendConfig cfg l root c)).mapError
    ofBackendClean
  pure (xv, xl, stacked, program, exports)

/-- What the recheck path makes up to the laid-out typed x86 program, before
`X86.Program.check`: every level, the stacked and laid-out programs, each
export's block, the provenance the object will carry, and the roots. -/
structure Typed where
  src : Src.Program
  checked : Src.Relevance.Checked
  lam : Lam.Program
  anf : Anf.Program
  fir : Fir.Program
  own : Own.Program
  cfg : Cfg.Program
  lowered : Rt.Lowered
  xv : Xv.VProgram
  xl : Xv.LProgram
  stacked : Xv.Stacking.Stacked
  /-- The laid-out typed program. -/
  program : X86.Program
  exports : List (String × X86.BlockId)
  provenance : X86.ELF.Provenance
  roots : List Root

/-- What the recheck path makes up to the lowered Lir program (its front
half, `runLir`): every level from the checked source to Lir. -/
structure Front where
  src : Src.Program
  checked : Src.Relevance.Checked
  lam : Lam.Program
  anf : Anf.Program
  fir : Fir.Program
  own : Own.Program
  cfg : Cfg.Program
  lowered : Rt.Lowered

/-- The inputs the end-to-end theorems about a front half made under
certificate `c` cover (`Recheck.Covered`). -/
def Front.Covered (f : Front) (c : Cert) : Nat × List Nat → Prop :=
  Recheck.Covered c.mid f.src f.lam f.anf

/-- The recheck path up to the lowered Lir program (the front half):
the front end, erasure, the middle end, Fir, Own and Cfg, the roots'
parameter check, the switch check (`Rt.checkSwitches`, which discharges
`Rt.lower_correct`'s `SwitchOk` without types) and `Rt.lower`. -/
def runLir (cfg : Config) (P : Src.Program) (c : Cert) : Except Err Front := do
  let (src, checked) ← front cfg P c
  let (lam, _) ← (Lam.erase src checked).mapError Err.ofErase
  let (anf, fir, own, C) ← middle c src lam cfg.maxBackWork
  checkParams cfg C (List.zipIdx C.exports |>.map fun (f, i) => (i, f))
  (Rt.checkSwitches C).mapError Err.ofSwitch
  let lowered ← (Rt.lower { names := cfg.names } C).mapError Err.ofRt
  pure { src, checked, lam, anf, fir, own, cfg := C, lowered }

/-- The recheck path up to the laid-out typed program: `run` without its
final checks and encodings (`Program.check`, E1/E2 and the ELF writer). -/
def runTyped (cfg : Config) (P : Src.Program) (c : Cert) : Except Err Typed := do
  let f ← runLir cfg P c
  let root := (f.src.roots.head?.map (·.1)).getD default
  let (xv, xl, stacked, program, exports) ← backTyped cfg f.lowered root c
  let rows := (List.range f.src.roots.length).zip (f.src.roots.zip (f.cfg.exports.zip f.lowered.roots))
  let roots := rootsOf cfg f.src f.cfg f.lowered rows
  pure { src := f.src, checked := f.checked, lam := f.lam, anf := f.anf, fir := f.fir, own := f.own
         cfg := f.cfg, lowered := f.lowered, xv, xl, stacked, program, exports
         provenance := cfg.provenance.getD (defaultProvenance root), roots }

/-- The recheck path (D17): the object `P` compiles to under certificate `c`,
or the stage and code that declined or rejected it: `runTyped`, then
`checkSymbols` (every export its own symbol) and `Backend.finish` (`Program.check`, E1/E2 and
the ELF writer). **Precondition:** `P` came from ingress (`Recheck.ingress`,
through `Src.Ingress.readConsts`), which bounds every term's depth by `Src.maxTermDepth`,
reused shares included, or passed `checkSrc`; the front end recurses on its
terms before any later budget applies, so a deeper program can overflow an
8 MiB stack. From erasure on every level is bounded by the middle end's budgets
(`Anf.Budget`). -/
def run (cfg : Config) (P : Src.Program) (c : Cert) : Except Err Artifact := do
  let t ← runTyped cfg P c
  checkSymbols t.stacked.exports
  let backend ← (Backend.finish t.xl.main t.stacked t.program t.exports t.provenance).mapError
    ofBackendClean
  pure { src := t.src, checked := t.checked, lam := t.lam, anf := t.anf, fir := t.fir
         own := t.own, cfg := t.cfg, lowered := t.lowered, xv := t.xv, xl := t.xl, backend
         roots := t.roots }

end IxCC.Recheck
