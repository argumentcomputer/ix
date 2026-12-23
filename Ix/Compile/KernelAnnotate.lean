module

public import Ix.LeanIngress
public import Ix.KernelCheck.Step
public import Ix.Compile.BinderData
public import Ix.Compile.BinderRead
public import Ix.Compile.Parallel
public import Ix.Compile.FrontEnd
public import Ix.CompileM
public import Ix.KernelDisplay.Render

public section

/-!
# The compiler's binder-data annotator: IxCK's pass over the Lean source

`ix compile` writes every block record's binder-data section while it builds
the record, before the record is hashed (`Ix.CompileM.withBinderSection`). This
module is the annotator it runs there. The data are IxCK's: its annotation pass
(`annotateBodyI`, its telescope loops `annotatePisI`/`annotateLamsI`) writes at
every binder the zero-ness of the codomain sort, by `annotPwPiI`/`annotPwLamI`
on the annotated opened body; nothing here infers anything itself.

**The reading first.** Most records show every binder's datum in their Lean
source without inference (`Ix.Compile.BinderRead`: a ∀-body's sort from its
head's declared type, a λ-run's from the sort of the type it stands at); those
records are read and never walked. The rest are walked as below.

**The environment.** Beside the compile, on a task of its own (`installTask`),
the constants whose source does not
read are found (`Ix.Compile.BinderRead.sourceReads`: the records the walk will
see), and IxCK ingests their install closure (`restrictClosure`) from the
compile's own input in Source mode (`Ix.LeanIngress`: every constant keyed by its
Lean name, or its role's key) and installs it with phase A of its fold
(`annotDeclStepWithUserAxioms`, at the committed bundle's evidence), once, in
dependency order (`install`), a wave of the dependency levels at a time on workers
that each build an environment of their own (`phaseAWorkers`). Unsafe and partial
groups go through the typing
tier; a declaration that fails is retried after them, and one refused again
(a compiler-trust axiom, say) enters without its checks, with its
annotated type (`lenient`); a structure the install leaves without a projection
table gets one (`addTables`). The installed
environment and IxCK's core over it are marked persistent: every worker reads
them, none writes them. Only a record the reading leaves waits for the install;
a compile whose records all read never does. The install's parallel work runs on
threads of its own (`parMap`), so a compile whose workers all wait for it cannot
starve it; an install no record reads is abandoned.

**The walk.** For a block record, each root is walked beside its member's
Source term (the Lean source converted as the ingress converts it): the
record's tree gives the numbering (its `lam`, `all` and `share` nodes in
pre-order, a share's entry a block of its own, one variant per distinct node
list), the Source term gives the leaves, and a datum's parameters are written
in the record's numbering (a large eliminator's source numbers its motive
universe last, its record first). The walk is IxCK's pass over the pair:
a run of binders of one kind is opened in bulk, its leaf annotated, the datum
computed once at the leaf (every binder of the run has it, since the
zero-ness of `imax u v` is that of `v`) and the run closed with one
`abstractRangeC`; a `let` is ζ-reduced, its type and value annotated first; a
share is walked once per context of the variables it can name and per source
term (content-equal constants, `HAdd` and `HSub` say, share one record entry and
differ in the source). IxCK's core runs at `annotatorMode`; where its datum
function fails at a λ-run, the run takes the zero-ness of the sort of the type it
stands at (`Expect`). Each record's
caches start empty and are dropped with it.

Where phase A annotated a root and stored it (a definition's type and value, a
theorem's, an opaque's or an axiom's type), the root's data are read off the
stored term beside the record's tree (`walkStored`), and nothing is inferred
again. A theorem's or an opaque's value, a block's or a quotient's roots, and a
root whose stored term and record differ are walked.

**Unsafe and partial records** carry the undecided section
(`Ix.CompileM.undecidedSection`). So does a record whose sources the annotator
cannot find or align, and every binder whose datum IxCK's function cannot
compute, or under which something is undecided, is the undecided node.

The annotator is a pure function of its input (the installed environment, the
record and its sources): a record waits for the install's task and reads its
value. It is not trusted: the compiler keeps its section only
in canonical form (`Ix.CompileM.sectionAdmissible`), and a checker validates
every datum it reads.
-/

namespace Ix.Compile.KernelAnnotate

open Ix.Kernel (FEnv PropWhen BinderMeta)
open Ix.Kernel.Reader (CName CExpr CDecl ReadError State)
open Ix.LeanIngress
open IxVM.PwHints (Node Block)

abbrev KExpr := Ix.Kernel.Expr .source
abbrev CM := Ix.Kernel.Cached.CheckCM .source

/-! ## The install's own threads

The install runs beside the compile (`installTask`), whose workers may all be
waiting for it: its parallel work runs on threads of its own (`.dedicated`),
never on the runtime's pool, and it ends at its next step once `stop` holds (it
is abandoned: no record will read it). -/

/-- `xs.map f` on at most `threads` dedicated threads, each taking the next
`grain` elements until none are left; `none` where `stop` held. -/
def parMap {α β : Type} (threads : Nat) (stop : IO Bool) (f : α → β) (xs : Array α)
    (grain : Nat := 64) : IO (Option (Array β)) := do
  let grain := max 1 grain
  let slices := (xs.size + grain - 1) / grain
  if slices == 0 then return some #[]
  let next ← IO.mkRef 0
  let run : IO (Option (Array (Nat × Array β))) := do
    let mut made := #[]
    for _ in [:slices] do
      let s ← next.modifyGet fun s => (s, s + 1)
      if s ≥ slices then break
      if ← stop then return none
      made := made.push (s, (xs.extract (s * grain) ((s + 1) * grain)).map f)
    return some made
  let mut tasks := #[]
  for _ in [:max 1 (min threads slices)] do
    tasks := tasks.push (← IO.asTask run (prio := .dedicated))
  let mut parts : Array (Array β) := Array.replicate slices #[]
  let mut halted := false
  for t in tasks do
    match ← IO.ofExcept (← IO.wait t) with
    | some made => for (s, ys) in made do parts := parts.set! s ys
    | none => halted := true
  return if halted then none else some parts.flatten

/-- What an abandoned install returns. -/
def abandoned : String := "binder data: the install was abandoned"

/-! ## The installed environment -/

/-- The mode IxCK's core runs at for the annotator. The annotation pass is the
same at both modes (it is ungated). At `.verified` its certificates re-check
every argument, β-redex and projection the walk builds, so a term the walk got
wrong shows as an undecided binder rather than as a datum. -/
def annotatorMode : Ix.Kernel.CheckMode := .verified

/-- IxCK's environment of a compile's input, and what installing it found. -/
structure Installed where
  fe : FEnv .source
  core : Ix.Kernel.Cached.CoreFnsI .source
  installed : Nat := 0
  /-- the groups or declarations the ingress or the install refused, and why -/
  failures : Array (String × String) := #[]
  /-- the refused declarations entered without their checks (`lenient`) -/
  lenient : Nat := 0
  /-- phase A's waves -/
  waves : Nat := 0
  /-- projection tables added for structures the install left without one, and
  those skipped because the structure is a proposition -/
  tablesAdded : Nat := 0
  tablesProp : Nat := 0
  /-- the phases' times (ms) -/
  times : Array (String × Nat) := #[]
  /-- when the install started and ended (`IO.monoMsNow`) -/
  startMs : Nat := 0
  endMs : Nat := 0

/-- Whether `k` occurs anywhere in `e`. -/
private def exprMentionsConst (k : Ix.Kernel.Key .source) : KExpr → Bool
  | .const n _ => n == k
  | .app f a => exprMentionsConst k f || exprMentionsConst k a
  | .lam t b _ => exprMentionsConst k t || exprMentionsConst k b
  | .forallE t b _ => exprMentionsConst k t || exprMentionsConst k b
  | .letE t v b _ => exprMentionsConst k t || exprMentionsConst k v || exprMentionsConst k b
  | .proj _ _ s => exprMentionsConst k s
  | _ => false

/-- Whether `k` occurs in any of the `nF` field domains of constructor type `cty`
(skipping `nP` parameters and ignoring the final return type `T p₁ … pₙ`). -/
private def ctorFieldsMention (k : Ix.Kernel.Key .source) (nP nF : Nat) (cty : KExpr) : Bool :=
  let rec skipP : Nat → KExpr → KExpr
    | 0, e => e
    | n + 1, .forallE _ b _ => skipP n b
    | _, e => e
  let rec checkF : Nat → KExpr → Bool
    | 0, _ => false
    | n + 1, .forallE dom b _ => exprMentionsConst k dom || checkF n b
    | _, _ => false
  checkF nF (skipP nP cty)

/-- Number of leading `∀` binders in `e`. -/
private def countPis : KExpr → Nat
  | .forallE _ b _ => 1 + countPis b
  | _ => 0

/-- Annotate one expression against `core` without kernel verification or `constsResolveFC`. -/
private def fastAnn (core : Ix.Kernel.Cached.CoreFnsI .source) (e : KExpr) : Option KExpr :=
  match (core.annotate 0 e).run {} with
  | .ok (a, _) => some a
  | .error _ => none

/-- Push a pinned basis block into `fe`, skipping constants already present. -/
private def pushBasis (fe : FEnv .source) (kind : Ix.Kernel.BasisKind) : FEnv .source :=
  kind.declsA.foldl (fun fe ci => if (fe.find? ci.name).isNone then fe.push ci else fe) fe

/-- One-constructor, index-free safe structures of `env` as `(typeFormer, ctor)` keys. -/
def structCandidates (env : Ix.Environment) :
    Array (Ix.Kernel.Key .source × Ix.Kernel.Key .source) := Id.run do
  let mut out : Array (Ix.Kernel.Key .source × Ix.Kernel.Key .source) := #[]
  for (_, ci) in env.consts do
    let .inductInfo v := ci | continue
    unless v.numIndices == 0 && v.ctors.size == 1 && !v.isUnsafe do continue
    let some c := v.ctors[0]? | continue
    out := out.push (ingressKey v.cnst.name, ingressKey c)
  return out

/-- Field sorts of a single-constructor structure from its constructor's annotated type,
for building projection-guard levels on propositional structures. -/
private def structFieldSorts (mode : Ix.Kernel.CheckMode) (fe : FEnv .source)
    (cty : KExpr) (nP nF : Nat) : Option (List Ix.Kernel.Level) := do
  let (_, afterP) ← Ix.Kernel.openPisAtFvars nP cty 0
  let (fvs, _) ← Ix.Kernel.openPisAtFvars nF afterP nP
  let core := Ix.Kernel.Cached.coreKnotI mode fe Ix.Kernel.checkFuel
  let act : CM (List Ix.Kernel.Level) := do
    let mut sorts : Array Ix.Kernel.Level := Array.emptyWithCapacity nF
    let mut depth := nP
    for fv in fvs do
      let .fvar _ dom := fv | throw (.internal "structFieldSorts: expected fvar")
      let ty ← core.infer depth dom
      let u ← Ix.Kernel.Cached.ensureSortI core depth ty
      sorts := sorts.push u
      depth := depth + 1
    pure sorts.toList
  match act.run {} with
  | .ok (sorts, _) => some sorts
  | .error _ => none

/-- **Projection tables for the structures the install left without one**: every
one-constructor, index-free inductive in `cands` with fields, whose type former
and constructor are installed and whose projection table is not. The table is
built as IxCK's native route builds it: bodies from `structProjBodiesC`, parent
result sort from the type former's type, and guard levels from the field sorts
for propositional structures. -/
def addTablesFrom (cands : Array (Ix.Kernel.Key .source × Ix.Kernel.Key .source))
    (fe : FEnv .source) : FEnv .source × Nat × Nat := Id.run do
  let mut fe := fe
  let mut added := 0
  let mut prop := 0
  for (T, C) in cands do
    if (fe.findProj? T 0).isSome then continue
    let (some (.indInfo cvT _), some (.ctorInfo cvC nP nF)) := (fe.find? T, fe.find? C) | continue
    if nF == 0 then continue
    let some bodies := Ix.Kernel.Cached.structProjBodiesC T nP nF cvC.type | continue
    let .sort u := Ix.Kernel.Expr.piResult cvT.type | continue
    if Ix.Kernel.Level.isEquiv u .zero == some true then
      match structFieldSorts annotatorMode fe cvC.type nP nF with
      | some sorts =>
        let guards := Ix.Kernel.structProjGuards cvC.type nP nF sorts
        fe := fe.push (.projInfo ⟨T, cvT.levelParams, nP, C, nF, u, bodies, guards, 0⟩)
        added := added + 1
      | none =>
        prop := prop + 1
      continue
    fe := fe.push (.projInfo ⟨T, cvT.levelParams, nP, C, nF, u, bodies, List.replicate nF u, 0⟩)
    added := added + 1
  return (fe, added, prop)

def addTables (env : Ix.Environment) (fe : FEnv .source) : FEnv .source × Nat × Nat :=
  addTablesFrom (structCandidates env) fe

/-- Whether every constant a declaration's annotated terms name is installed
(only called on the rare retry path; never walks theorem proof bodies). -/
def resolves (fe : FEnv .source) (d : CDecl .source) : Bool :=
  match d with
  | .defnDecl cv v _ =>
    Ix.Kernel.Cached.constsResolveFC fe cv.type && Ix.Kernel.Cached.constsResolveFC fe v
  | .thmDecl cv _ | .opaqueDecl cv _ | .axiomDecl cv =>
    Ix.Kernel.Cached.constsResolveFC fe cv.type
  | _ => true

/-- The name a declaration is reported under. -/
def declName (d : Ix.Kernel.Declaration .source) : String :=
  match d.names.head? with
  | some k => toString k
  | none => "?"

/-- Whether `d` is a standalone non-inductive declaration that can be annotated
purely read-only against a shared `FEnv` without intermediate pushes. -/
private def isFastStandalone : CDecl .source → Bool
  | .defnDecl .. | .thmDecl .. | .axiomDecl .. | .opaqueDecl .. => true
  | _ => false

/-- Annotation-only install of a standalone declaration against read-only `fe`:
no kernel type-checking, no `constsResolveFC`, no `Nat` equation certification,
no theorem-value walk. -/
private def fastAnnotStandalone (mode : Ix.Kernel.CheckMode) (fe : FEnv .source)
    (d : CDecl .source) : Option (Array (Ix.Kernel.ConstantInfo .source)) :=
  match d with
  | .defnDecl cv v h =>
    if (fe.find? cv.name).isSome then some #[]
    else
      let core := Ix.Kernel.Cached.coreKnotI mode fe Ix.Kernel.checkFuel
      (fastAnn core cv.type).bind fun ty =>
      (fastAnn core v).map fun val =>
        #[.defnInfo { cv with type := ty } val h]
  | .thmDecl cv v =>
    if (fe.find? cv.name).isSome then some #[]
    else
      let core := Ix.Kernel.Cached.coreKnotI mode fe Ix.Kernel.checkFuel
      (fastAnn core cv.type).map fun ty =>
        #[.thmInfo { cv with type := ty } v]
  | .axiomDecl cv | .opaqueDecl cv _ =>
    if (fe.find? cv.name).isSome then some #[]
    else
      let core := Ix.Kernel.Cached.coreKnotI mode fe Ix.Kernel.checkFuel
      (fastAnn core cv.type).map fun ty =>
        #[.axiomInfo { cv with type := ty }]
  | _ => none

/-- Annotation-only install of an inductive block directly into uniquely owned `fe`:
recognizes pinned basis blocks (`Nat`, `Eq`, `PUnit`, `Empty`, `False`), otherwise
annotates formers (with syntactic `IndCaps`), constructors, and recursors in order
without full kernel inductive verification. -/
private def fastIndBlock (mode : Ix.Kernel.CheckMode) (fe : FEnv .source)
    (block : List (Ix.Kernel.ConstantInfo .source)) (nP : Nat) : Option (FEnv .source) := Id.run do
  if let some kind := Ix.Kernel.basisPinHit block then
    return some (pushBasis fe kind)
  let inds := block.filter fun | .indInfo .. => true | _ => false
  let ctors := block.filter fun | .ctorInfo .. => true | _ => false
  let recs := block.filter fun | .recInfo .. => true | _ => false
  let indNames := inds.map (·.name)
  let mut fe := fe
  -- Single-former, single-constructor structure caps match `nativeCapsAt` syntactically.
  match inds, ctors with
  | [.indInfo cvT _], [.ctorInfo cvC nP' nF] =>
    let core := Ix.Kernel.Cached.coreKnotI mode fe Ix.Kernel.checkFuel
    let some tyA := fastAnn core cvT.type | return none
    let nIdx := countPis tyA - nP
    let resSort := match Ix.Kernel.Expr.piResult tyA with | .sort u => u | _ => .zero
    let isProp := Ix.Kernel.Level.isEquiv resSort .zero == some true
    let isRec := ctorFieldsMention cvT.name nP nF cvC.type
    let caps : Ix.Kernel.IndCaps .source := {
      eta := nIdx == 0 && !isProp && !isRec
      etaCtor := some cvC.name
      etaParams := nP
      etaFields := nF
      unitlike := nIdx == 0 && nF == 0
      unitParams := nP
      ruleK := nF == 0 && isProp
      sortZ := Ix.Kernel.piResultZ tyA
      all := [cvT.name]
      nparams := nP
      ctors := [cvC.name] }
    if (fe.find? cvT.name).isNone then
      fe := fe.push (.indInfo { cvT with type := tyA } caps)
    let coreC := Ix.Kernel.Cached.coreKnotI mode fe Ix.Kernel.checkFuel
    let some ctyA := fastAnn coreC cvC.type | return none
    if (fe.find? cvC.name).isNone then
      fe := fe.push (.ctorInfo { cvC with type := ctyA } nP' nF)
    -- Push the structure's projection table inline so downstream `.proj` expressions
    -- (e.g. `Add.add`, `HAdd.hAdd`, `Prod.fst`) annotate in subsequent waves.
    if nIdx == 0 && nF > 0 && (fe.findProj? cvT.name 0).isNone then
      if let some bodies := Ix.Kernel.Cached.structProjBodiesC cvT.name nP nF ctyA then
        let guards? : Option (List Ix.Kernel.Level) :=
          match structFieldSorts mode fe ctyA nP nF with
          | some sorts => some (Ix.Kernel.structProjGuards ctyA nP nF sorts)
          | none => if isProp then none else some (List.replicate nF resSort)
        if let some guards := guards? then
          fe := fe.push (.projInfo ⟨cvT.name, cvT.levelParams, nP, cvC.name, nF, resSort, bodies, guards, 0⟩)
  | _, _ =>
    let coreI := Ix.Kernel.Cached.coreKnotI mode fe Ix.Kernel.checkFuel
    for ci in inds do
      let .indInfo cv _ := ci | continue
      let some tyA := fastAnn coreI cv.type | return none
      let caps : Ix.Kernel.IndCaps .source := {
        sortZ := Ix.Kernel.piResultZ tyA
        all := indNames
        nparams := nP }
      if (fe.find? cv.name).isNone then
        fe := fe.push (.indInfo { cv with type := tyA } caps)
    let coreC := Ix.Kernel.Cached.coreKnotI mode fe Ix.Kernel.checkFuel
    for ci in ctors do
      let .ctorInfo cv nP' nF := ci | continue
      let some tyA := fastAnn coreC cv.type | return none
      if (fe.find? cv.name).isNone then
        fe := fe.push (.ctorInfo { cv with type := tyA } nP' nF)
  -- Provision recursor headers first so recursive rule RHSs can look them up.
  let mut provRecs : Array (Ix.Kernel.ConstantVal .source × Nat × Nat × List (Ix.Kernel.RecRule .source)) := #[]
  for ci in recs do
    let .recInfo cv m p rules := ci | continue
    let coreR := Ix.Kernel.Cached.coreKnotI mode fe Ix.Kernel.checkFuel
    let some tyA := fastAnn coreR cv.type | return none
    let cvA := { cv with type := tyA }
    fe := fe.push (.recInfo cvA m p [])
    provRecs := provRecs.push (cvA, m, p, rules)
  let coreRules := Ix.Kernel.Cached.coreKnotI mode fe Ix.Kernel.checkFuel
  for (cvA, m, p, rules) in provRecs do
    let some rulesA := rules.mapM fun r => (fastAnn coreRules r.rhs).map fun rhs =>
      let (ctorNParams, ctorLps) := match fe.find? r.ctor with
        | some (.ctorInfo cvC cNP _) => (cNP, cvC.levelParams)
        | _ => (nP, cvA.levelParams)
      let fire : Ix.Kernel.RecRuleFire .source := match r.fire with
        | .nested .. => r.fire
        | _ =>
          if Ix.Kernel.Expr.recRulePlain cvA.type m p ctorNParams ctorLps then .plain
          else if p ≤ m then
            match cvA.type.stripPis m with
            | some (_, .forallE dom _ _) =>
              match dom.getAppFn with
              | .const _ lvls =>
                let args := dom.getAppArgs
                let k := m - p
                let pins := (args.take ctorNParams).map (Ix.Kernel.Expr.lowerBVars k 0)
                if args.length == ctorNParams + k &&
                    args.take ctorNParams == pins.map (Ix.Kernel.Expr.liftLooseBVars k 0) &&
                    args.drop ctorNParams == (List.range k).map (fun i => Ix.Kernel.Expr.bvar (k - 1 - i)) then
                  .nested lvls pins
                else .inert
              | _ => .inert
            | _ => .inert
          else .inert
      Ix.Kernel.recRuleBits fe.find? cvA.name
        { r with ctorParams := ctorNParams, fire, rhs,
                 paramsBlind := match fire with | .plain => true | _ => false }
      | return none
    fe := fe.push (.recInfo cvA m p rulesA)
  return some fe

/-- Annotation-only install of any declaration directly into uniquely owned `fe`. -/
private def fastInstallSeq (mode : Ix.Kernel.CheckMode) (fe : FEnv .source)
    (d : CDecl .source) : Option (FEnv .source) :=
  match d with
  | .basisDecl kind => some (pushBasis fe kind)
  | .quotDecl k cv =>
    match k with
    | .type => some (pushBasis fe .quotK)
    | _ =>
      if (fe.find? cv.name).isSome then some fe
      else
        let core := Ix.Kernel.Cached.coreKnotI mode fe Ix.Kernel.checkFuel
        (fastAnn core cv.type).map fun ty => fe.push (.axiomInfo { cv with type := ty })
  | .indDecl block nP => fastIndBlock mode fe block nP
  | d =>
    (fastAnnotStandalone mode fe d).map fun cis =>
      cis.foldl (fun fe ci => if (fe.find? ci.name).isNone then fe.push ci else fe) fe

/-- **Single-`FEnv` work-stealing Phase A**: maintains one `FEnv` (never replicated
across workers). Wave 0 runs sequentially; in each subsequent wave, standalone
single-decl groups run in parallel reading the immutable `fe` from earlier waves
via dynamic work-stealing (`parMap`, `grain := 4`), then their annotated constants
are pushed into `fe` in place (`RC = 1`), followed by any inductive/basis/quot or
multi-decl group in that wave. -/
def phaseAFast (mode : Ix.Kernel.CheckMode)
    (prepared : Array (CDecl .source)) (groupOf : Array Nat) (waves : Array (Array Nat))
    (workers : Nat) (stop : IO Bool) : IO (FEnv .source × Array Nat) := do
  if waves.isEmpty then
    return (Ix.Kernel.mkFEnv Ix.Kernel.Env.empty, #[])
  let mut fe : FEnv .source := Ix.Kernel.mkFEnv Ix.Kernel.Env.empty
  let mut retry : Array Nat := #[]
  for i in waves[0]! do
    if ← stop then return (fe, retry)
    match fastInstallSeq mode fe prepared[i]! with
    | some fe' => fe := fe'
    | none => retry := retry.push i
  if waves.size ≤ 1 || (← stop) then
    return (fe, retry)
  let threads := max 1 workers
  for h : k in [1:waves.size] do
    if ← stop then return (fe, retry)
    let wave := waves[k]
    if wave.isEmpty then continue
    -- Declarations in a multi-declaration group may reference each other within the wave.
    let mut gCount : Std.HashMap Nat Nat := Std.HashMap.emptyWithCapacity wave.size
    for i in wave do
      let g := groupOf[i]?.getD i
      gCount := gCount.insert g (gCount.getD g 0 + 1)
    let mut parItems : Array Nat := #[]
    let mut seqItems : Array Nat := #[]
    for i in wave do
      let g := groupOf[i]?.getD i
      if gCount.getD g 0 == 1 && isFastStandalone prepared[i]! then
        parItems := parItems.push i
      else
        seqItems := seqItems.push i
    if parItems.size ≥ 4 && threads > 1 then
      let some results ← parMap threads stop
          (fun i => (i, fastAnnotStandalone mode fe prepared[i]!)) parItems (grain := 4)
        | return (fe, retry)
      for (i, res) in results do
        match res with
        | some cis =>
          for ci in cis do
            if (fe.find? ci.name).isNone then fe := fe.push ci
        | none => retry := retry.push i
    else
      for i in parItems do
        match fastAnnotStandalone mode fe prepared[i]! with
        | some cis =>
          for ci in cis do
            if (fe.find? ci.name).isNone then fe := fe.push ci
        | none => retry := retry.push i
    for i in seqItems do
      match fastInstallSeq mode fe prepared[i]! with
      | some fe' => fe := fe'
      | none => retry := retry.push i
  return (fe, retry)

def readErrorString : ReadError → String
  | .malformed m => s!"malformed: {m}"
  | .declined m => s!"declined: {m}"

private instance : Nonempty (FEnv .source) := ⟨Ix.Kernel.mkFEnv Ix.Kernel.Env.empty⟩

private instance : Nonempty (Ix.Kernel.Cached.CoreFnsI .source) :=
  ⟨Ix.Kernel.Cached.coreKnotI .verified (Ix.Kernel.mkFEnv Ix.Kernel.Env.empty) 0⟩

/-- `Ix.LeanIngress.graphOf`, with each group's literal kinds (`literalKinds`,
a walk of all its terms, `none` for a group that does not convert) computed
beforehand, in parallel (`kinds`): the same graph. -/
def graphOfPar (kinds : Array (Option (Bool × Bool))) (blocks : Ix.CondensedBlocks) (groups : Array Group)
    (converted : Array (Except ReadError Converted)) : Graph := Id.run do
  let supportNames := Ix.Kernel.Reader.strLitSupportNames
  let mut groupOf : Ix.Map TableName Nat := {}
  let mut supportOf : Std.HashMap (CName .source) Nat := {}
  for (g, i) in groups.zipIdx do
    for n in g.names do
      groupOf := groupOf.insert n i
      if let some k := supportNames.find? (nameIs n) then supportOf := supportOf.insert k i
  let mut hard : Array (Array Nat) := #[]
  let mut unplaced : Array (Option ReadError) := #[]
  for (g, i) in groups.zipIdx do
    let mut seenLo : Ix.Set TableName := {}
    let mut ds : Std.HashSet Nat := {}
    let mut bad : Option ReadError := none
    for n in g.names do
      let some lo := blocks.lowLinks.get? n
        | if bad.isNone then
            bad := some (.malformed s!"constant {ingressName n} is not in the condensation")
      if seenLo.contains lo then continue
      seenLo := seenLo.insert lo
      for r in (blocks.blockRefs.get? lo).getD {} do
        match groupOf.get? r with
        | some j => if j != i then ds := ds.insert j
        | none =>
          if bad.isNone then
            bad := some (.malformed s!"references {ingressName r}, which is not in the environment")
    hard := hard.push (ds.toArray.qsort (· < ·))
    unplaced := unplaced.push bad
  let support (names : List (CName .source)) : Array Nat :=
    names.foldl (fun acc n => match supportOf[n]? with
      | some j => if acc.contains j then acc else acc.push j
      | none => acc) #[]
  let natTargets := support Ix.Kernel.Reader.natLitSupportNames
  let strTargets := support supportNames
  let literal := kinds.zipIdx.map fun (k, i) => match k with
    | some (nat, str) => (if str then strTargets else if nat then natTargets else #[]).filter (· != i)
    | none => #[]
  return ⟨groups, converted, hard, literal, unplaced⟩

/-- IxCK's prelude in Source mode. -/
def prelude? : Except String (Ix.Kernel.Reader.Prelude .source) :=
  match (Ix.Kernel.Reader.builtinPrelude : Except String (Ix.Kernel.Reader.Prelude .source)) with
  | .ok p => .ok p
  | .error e => .error s!"binder data: the prelude does not read: {e}"

/-- **Install the compile's input** in Source mode over the prelude `pre`
using annotation-only single-`FEnv` `phaseAFast` (no full kernel verification,
no `W× FEnv` duplication, no `stepTier` / `mkFEnv` rebuilds). `abandoned` once
`stop` holds. A safe declaration left out (its ingest fails, or it names a
constant the install lacks) fails the install. -/
def install (env : Ix.Environment) (blocks : Ix.CondensedBlocks)
    (pre : Ix.Kernel.Reader.Prelude .source) (workers : Nat := 32) (stop : IO Bool := pure false) :
    IO (Except String Installed) := do
  let mode := annotatorMode
  let threads := max workers 1
  let t0 ← IO.monoMsNow
  let structCands := structCandidates env
  let groups ← IO.lazyPure fun _ => groupsOf env blocks
  let tGroups ← IO.monoMsNow
  let some converted ← parMap threads stop convert groups (grain := 16) | return .error abandoned
  let tConv ← IO.monoMsNow
  let some kinds ← parMap threads stop (fun (c : Except ReadError Converted) => match c with
      | .ok c => some (literalKinds c)
      | .error _ => none) converted (grain := 16)
    | return .error abandoned
  let g ← IO.lazyPure fun _ => graphOfPar kinds blocks groups converted
  let tGraph ← IO.monoMsNow
  if ← stop then return .error abandoned
  let tierConv : Array (Option (Except ReadError (Ix.Kernel.Tier.TierDecl .source))) ←
    IO.lazyPure fun _ => groups.map fun grp => if isTierGroup grp then some (convertTier grp) else none
  let groupNames : Array String := groups.map fun grp =>
    match grp.names[0]? with
    | some n => n.pretty
    | none => "?"
  let groupCount := groups.size
  let gT : Graph := { g with converted := g.converted.zipIdx.map fun (c, i) =>
    if (tierConv[i]!).isSome then .ok (.definitions #[]) else c }
  let sched ← IO.lazyPure fun _ => scheduleOf gT
  let t1 ← IO.monoMsNow
  let groupName (gi : Nat) : String := groupNames[gi]?.getD "?"
  let mut glevel : Array Nat := Array.replicate groupCount 0
  for (gi, _) in sched do
    let l := (gT.hard[gi]! ++ gT.literal[gi]!).foldl (fun m j => max m (glevel[j]! + 1)) 0
    glevel := glevel.set! gi l
  let mut st : State .source := pre.state
  let mut lowered : Array (CDecl .source) := #[]
  let mut levelOf : Std.HashMap (Ix.Kernel.Key .source) Nat := {}
  let mut groupKey : Std.HashMap (Ix.Kernel.Key .source) Nat := {}
  let mut tiers : Array (Nat × Ix.Kernel.Tier.TierDecl .source) := #[]
  let mut failures : Array (String × String) := #[]
  let mut safeRefused : Array (String × String) := #[]
  for (gi, c) in sched do
    if let some t := tierConv[gi]! then
      match t with
      | .ok d => tiers := tiers.push (gi, d)
      | .error e => failures := failures.push (groupName gi, readErrorString e)
      continue
    match c >>= fun c => lower st c with
    | .ok r =>
      st := st.commit r
      lowered := lowered ++ r.decls
      for d in r.decls do
        if let some k := d.names.head? then
          levelOf := levelOf.insert k glevel[gi]!
          groupKey := groupKey.insert k gi
    | .error e =>
      failures := failures.push (groupName gi, readErrorString e)
      safeRefused := safeRefused.push (groupName gi, readErrorString e)
  let t2 ← IO.monoMsNow
  if ← stop then return .error abandoned
  let some canon ← parMap threads stop canonDecl lowered (grain := 16) | return .error abandoned
  let tCanon ← IO.monoMsNow
  let prepared ← IO.lazyPure fun _ => Ix.Kernel.Frontend.preparePrelude pre.ix canon
  let tPrep ← IO.monoMsNow
  let front := pre.ix.decls.size
  let mut waves : Array (Array Nat) := #[]
  for h : i in [:prepared.size] do
    let l := if i < front then 0 else
      1 + ((prepared[i].names.head?.bind (levelOf[·]?)).getD 0)
    while waves.size ≤ l do waves := waves.push #[]
    waves := waves.modify l (·.push i)
  let mut groupOf : Array Nat := Array.mkEmpty prepared.size
  for h : i in [:prepared.size] do
    groupOf := groupOf.push ((prepared[i].names.head?.bind (groupKey[·]?)).getD i)
  let preparedSize := prepared.size
  let (feW, again) ← phaseAFast mode prepared groupOf waves workers stop
  if ← stop then return .error abandoned
  let mut fe := feW
  let mut ok := preparedSize - again.size
  let retry : Array (CDecl .source) := again.map (prepared[·]!)
  let t4 ← IO.monoMsNow
  let retried := retry.size
  let tiered := tiers.size
  -- Install partial/unsafe tier headers only (annotation-only, no `stepTier`/`mkFEnv`).
  for (_, d) in tiers do
    if ← stop then return .error abandoned
    let coreT := Ix.Kernel.Cached.coreKnotI mode fe Ix.Kernel.checkFuel
    for cv in d.headers do
      if (fe.find? cv.name).isNone then
        let tyA := (fastAnn coreT cv.type).getD cv.type
        fe := fe.push (.axiomInfo { cv with type := tyA })
    ok := ok + 1
  -- Retry declarations that failed before tiers installed (e.g. referencing a tier constant).
  for d in retry do
    if ← stop then return .error abandoned
    if !resolves fe d then
      failures := failures.push (declName d, "names a constant that is not installed")
      safeRefused := safeRefused.push (declName d, "names a constant that is not installed")
      continue
    match fastInstallSeq mode fe d with
    | some fe' =>
      fe := fe'
      ok := ok + 1
    | none =>
      failures := failures.push (declName d, "its annotation fails")
      -- Lenient header-only fallback so downstream declarations can still resolve.
      match d with
      | .defnDecl cv _ _ | .opaqueDecl cv _ | .axiomDecl cv | .thmDecl cv _ =>
        if (fe.find? cv.name).isNone then
          let coreL := Ix.Kernel.Cached.coreKnotI mode fe Ix.Kernel.checkFuel
          let tyA := (fastAnn coreL cv.type).getD cv.type
          fe := fe.push (.axiomInfo { cv with type := tyA })
      | _ => pure ()
  let refused := safeRefused
  unless refused.isEmpty do
    let shown := (refused.extract 0 5).toList.map fun (n, why) =>
      s!"{n} ({toString ((why.replace "\n" " ").take 160)})"
    return .error s!"binder data: the install left out {refused.size} safe declaration(s): {shown}"
  let (feT, tablesAdded, tablesProp) := addTablesFrom structCands fe
  fe := feT
  let t5 ← IO.monoMsNow
  let shared := fe
  let core := Ix.Kernel.Cached.coreKnotI mode shared Ix.Kernel.checkFuel
  let t6 ← IO.monoMsNow
  return .ok { fe := shared, core, installed := ok, failures, lenient := 0,
               waves := waves.size, tablesAdded, tablesProp, startMs := t0, endMs := t6,
               times := #[("groups", tGroups - t0), ("convert", tConv - tGroups),
                 ("graph", tGraph - tConv), ("schedule", t1 - tGraph), ("lower", t2 - t1),
                 ("canon", tCanon - t2), ("prepare", tPrep - tCanon),
                 ("phaseA", t4 - tPrep), ("retried (count)", retried), ("tier (count)", tiered),
                 ("tier+retry", t5 - t4), ("core", t6 - t5),
                 ("tables added (count)", tablesAdded), ("tables of propositions (count)", tablesProp)] }

/-! ## The install's restriction -/

/-- The constants a source term names, through its shared subterms once. -/
def exprRefs (e : Ix.Expr) (st : Std.HashSet Address × Std.HashSet Ix.Name) :
    Std.HashSet Address × Std.HashSet Ix.Name :=
  if st.1.contains e.getHash then st else
  let st := (st.1.insert e.getHash, st.2)
  match e with
  | .const n _ _ => (st.1, st.2.insert n)
  | .app f a _ => exprRefs a (exprRefs f st)
  | .lam _ t b _ _ => exprRefs b (exprRefs t st)
  | .forallE _ t b _ _ => exprRefs b (exprRefs t st)
  | .letE _ t v b _ _ => exprRefs b (exprRefs v (exprRefs t st))
  | .mdata _ x _ => exprRefs x st
  | .proj n _ x _ => exprRefs x (st.1, st.2.insert n)
  | _ => st
termination_by structural e

/-- **The install closure of the walked records `seeds`**: every constant their
whole terms name, then what installing each constant reached needs: a theorem's
type (nothing reduces its value), a definition's or an opaque's type and value,
any other constant's type and terms, and an inductive group whole (its types,
constructors and recursors). The role constants' closure (`Ix.Kernel.Key.ofName`:
the anchors and the pinned operations) is kept whole, theorems' proofs included:
installing a pinned operation reads the reference closure of its value and its
dependencies' roles, which its certificate ground must lie in
(`Ix.Kernel.evidenceLocal`). The closure, and that whole part of it, found on
`threads` threads of its own (`parMap`); `none` once `stop` holds. -/
def restrictClosure (env : Ix.Environment) (seeds : Array Ix.Name) (threads : Nat)
    (stop : IO Bool) : IO (Option (Std.HashSet Ix.Name × Std.HashSet Ix.Name)) := do
  let mut recsOf : Std.HashMap Ix.Name (Array Ix.Name) := {}
  for (n, ci) in env.consts do
    if let .recInfo r := ci then
      if let some first := r.all[0]? then recsOf := recsOf.insert first ((recsOf.getD first #[]).push n)
  let groupNames (first : Ix.Name) : Array Ix.Name :=
    match env.consts.get? first with
    | some (.inductInfo v) =>
      v.all ++ v.all.flatMap (fun t => match env.consts.get? t with
        | some (.inductInfo w) => w.ctors
        | _ => #[]) ++ recsOf.getD first #[]
    | _ => #[]
  let firstOf (ci : Ix.ConstantInfo) : Option Ix.Name := match ci with
    | .inductInfo v => v.all[0]?
    | .ctorInfo c => match env.consts.get? c.induct with
      | some (.inductInfo v) => v.all[0]?
      | _ => none
    | .recInfo r => r.all[0]?
    | _ => none
  let needs (whole : Bool) (ci : Ix.ConstantInfo) : Std.HashSet Ix.Name :=
    let terms : Array Ix.Expr := match ci with
      | .defnInfo d => #[d.cnst.type, d.value]
      | .opaqueInfo o => #[o.cnst.type, o.value]
      | .thmInfo t => if whole then #[t.cnst.type, t.value] else #[t.cnst.type]
      | .recInfo r => #[r.cnst.type] ++ r.rules.map (·.rhs)
      | ci => #[ci.getCnst.type]
    let refs := (terms.foldl (fun st t => exprRefs t st) ({}, {})).2
    match firstOf ci with
    | some first => (groupNames first).foldl (·.insert ·) refs
    | none => refs
  -- breadth first, each level's needs in parallel
  let needsOf (whole : Bool) (n : Ix.Name) : Std.HashSet Ix.Name :=
    match env.consts.get? n with
    | some ci => needs whole ci
    | none => {}
  -- Seed only from unread records plus the small literal-support constants (`Nat`, `String`, `Char`, `List`).
  -- Phase A never verifies role evidence or walks theorem bodies, so `keepValue` is empty.
  let litSupport : Array Ix.Name := env.consts.fold (init := #[]) fun acc n _ =>
    let k := ingressKey n
    if Ix.Kernel.Reader.strLitSupportNames.contains k then acc.push n else acc
  let mut seen : Std.HashSet Ix.Name := {}
  let roots := seeds.filter fun s => env.consts.contains s
  for s in roots do seen := seen.insert s
  for s in litSupport do seen := seen.insert s
  let some rootsNeed ← parMap threads stop (needsOf true) roots (grain := 16) | return none
  let some litNeed ← parMap threads stop (needsOf false) litSupport (grain := 16) | return none
  let mut level : Array (Std.HashSet Ix.Name) := rootsNeed ++ litNeed
  while !level.isEmpty do
    let mut next : Array Ix.Name := #[]
    for refs in level do
      for r in refs do
        unless seen.contains r do
          seen := seen.insert r
          next := next.push r
    let some l ← parMap threads stop (needsOf false) next (grain := 16) | return none
    level := l
  return some (seen, {})

/-- `env` restricted to the constants `inClosure` holds, a theorem `keepValue` does not
hold with a placeholder value (nothing reads a theorem's value). -/
def restrictEnv (env : Ix.Environment) (inClosure keepValue : Std.HashSet Ix.Name) : Ix.Environment :=
  let blank (n : Ix.Name) (ci : Ix.ConstantInfo) : Ix.ConstantInfo :=
    match ci with
    | .thmInfo t =>
      if keepValue.contains n then ci else .thmInfo { t with value := Ix.Expr.mkSort Ix.Level.mkZero }
    | _ => ci
  { env with consts := env.consts.fold (init := {}) fun m n ci =>
      if inClosure.contains n then m.insert n (blank n ci) else m }

/-- **Install a compile's input**: the constants whose source does not read
(`Ix.Compile.BinderRead.sourceReads`: the records the walk will see) are found, and
only their install closure (`restrictClosure`) is installed, theorems outside its
whole part with a placeholder value (nothing reads a theorem's value); its
condensation (`Ix.CondenseM`, as the compile's front end builds it), then
`install` over the prelude `pre`. The sources stay the input's. Its parallel work
runs on `2 * workers` threads of its own (`parMap`); `abandoned` once `stop`
holds. -/
def installInput (env : Ix.Environment) (pre : Ix.Kernel.Reader.Prelude .source)
    (workers : Nat := 32) (stop : IO Bool := pure false) : IO (Except String Installed) := do
  let threads := max workers 1
  let tc0 ← IO.monoMsNow
  let find : Ix.Compile.BinderRead.Find := fun n => env.get? n
  let some unread ← parMap threads stop
      (fun (nc : Ix.Name × Ix.ConstantInfo) =>
        if Ix.Compile.BinderRead.sourceReads find nc.2 then none else some nc.1) env.consts.toArray
      (grain := 256)
    | return .error abandoned
  let seeds := unread.filterMap id
  let seedsCount := seeds.size
  let tcP ← IO.monoMsNow
  if seeds.isEmpty then
    let emptyFe : FEnv .source := Ix.Kernel.mkFEnv Ix.Kernel.Env.empty
    let emptyCore := Ix.Kernel.Cached.coreKnotI annotatorMode emptyFe Ix.Kernel.checkFuel
    return .ok { fe := emptyFe, core := emptyCore, installed := 0, failures := #[], lenient := 0,
                 waves := 0, tablesAdded := 0, tablesProp := 0, startMs := tc0, endMs := tcP,
                 times := #[("seeds (count)", 0), ("installed constants (count)", 0),
                   ("prediction", tcP - tc0)] }
  let some (inClosure, keepValue) ← restrictClosure env seeds threads stop | return .error abandoned
  let envI := restrictEnv env inClosure keepValue
  let installedConstCount := envI.consts.size
  let tc1 ← IO.monoMsNow
  -- the reference graph as `Ix.Compile.FrontEnd.graph` builds it, then its condensation
  let some refs ← parMap threads stop (fun (nc : Ix.Name × Ix.ConstantInfo) =>
      (nc.1, (Ix.GraphM.run envI .init (Ix.graphConst nc.2)).1)) envI.consts.toArray
    | return .error abandoned
  let graph : Ix.Map Ix.Name (Ix.Set Ix.Name) := refs.foldl (fun out (n, rs) => out.insert n rs) {}
  let blocks ← IO.lazyPure fun _ => Ix.CondenseM.run graph
  let t1 ← IO.monoMsNow
  if ← stop then return .error abandoned
  return (← install envI blocks pre workers stop).map fun k =>
    { k with startMs := tc0,
             times := #[("seeds (count)", seedsCount), ("installed constants (count)", installedConstCount),
               ("prediction", tcP - tc0), ("restriction", tc1 - tcP),
               ("condense", t1 - tc1)] ++ k.times }

/-- **The install as a task beside the compile**: `installInput` on a thread of its
own, started at once; only a record the reading leaves to the walk waits for it
(`annotate`). It is abandoned at its next step once `stop` is set, its task is
cancelled or dropped, or the process ends, so that nothing waits for an install
no record reads: `stop` is set only where no record can read it again. -/
def installTask (env : Ix.Environment) (pre : Ix.Kernel.Reader.Prelude .source) (workers : Nat)
    (stop : IO.Ref Bool) : BaseIO (Task (Except String Installed)) :=
  let halt : IO Bool := do return (← stop.get) || (← IO.checkCanceled)
  BaseIO.asTask (prio := .dedicated) do
    match ← (installInput env pre workers halt).toBaseIO with
    | .ok r => pure r
    | .error e => pure (.error s!"binder data: the install failed: {e}")

/-! ## The walk -/

/-- Bitmask of exact loose de Bruijn variable indices referenced by `e`,
transitively through sharing table entries whose masks are in `masks`. -/
private def exprUsedMask (masks : Array Nat) : Ixon.Expr → Nat
  | .var i => 1 <<< i.toNat
  | .app f a => exprUsedMask masks f ||| exprUsedMask masks a
  | .lam t b | .all t b => exprUsedMask masks t ||| (exprUsedMask masks b >>> 1)
  | .letE _ _ t v b => exprUsedMask masks t ||| exprUsedMask masks v ||| (exprUsedMask masks b >>> 1)
  | .prj _ _ v => exprUsedMask masks v
  | .share n => masks.getD n.toNat 0
  | _ => 0

/-- Bottom-up loose-variable bitmasks for each sharing table entry. -/
private def sharingUsedMasks (sharing : Array Ixon.Expr) : Array Nat := Id.run do
  let mut masks : Array Nat := Array.emptyWithCapacity sharing.size
  for e in sharing do
    masks := masks.push (exprUsedMask masks e)
  return masks

/-- Extract only the `ctx` entries whose de Bruijn index bit is set in `mask`. -/
private def extractUsedMask (ctx : List KExpr) (mask : Nat) : Array KExpr := Id.run do
  if mask == 0 then return #[]
  let mut out : Array KExpr := #[]
  let mut cur := ctx
  let mut m := mask
  while m != 0 do
    match cur with
    | [] => break
    | c :: rest =>
      if (m &&& 1) == 1 then
        out := out.push c
      m := m >>> 1
      cur := rest
  return out

/-- What a record's walk reads. `large` and `params` are the root's numbering
of level parameters (`Ix.LeanIngress.Numbering`): a large eliminator's source
numbers its motive universe last, the record numbers it first. -/
structure Cx where
  fe : FEnv .source
  core : Ix.Kernel.Cached.CoreFnsI .source
  sharing : Array Ixon.Expr
  usedMasks : Array Nat
  large : Bool := false
  params : Nat := 0

/-- A source level parameter's index in the record's numbering (the inverse of
`Ix.LeanIngress.Numbering.pos`). -/
def Cx.recordParam (cx : Cx) (p : Nat) : Nat :=
  if cx.large then (if p + 1 == cx.params then 0 else p + 1) else p

/-- The node of a decided datum, its parameters in the record's numbering. -/
def Cx.nodeOf (cx : Cx) (pw : PropWhen) : Node :=
  match pw.toList? with
  | none => .binder none
  | some ps => .binder (some ((ps.map cx.recordParam).toArray.qsort (· < ·)))

/-- A record's walk state: the sharing entries' variants (by node list) and
blocks, and the memo of share sites under the same numbering and context. -/
structure WState where
  variants : Std.HashMap Nat (Std.HashMap (Array Node) Nat) := {}
  blocks : Array Block := #[]
  memo : Std.HashMap (Nat × Bool × Array KExpr × Option PropWhen × KExpr) (KExpr × Nat × Bool) := {}
  /-- the stored walk's memo (`walkStored`): the variant of a share site -/
  memoS : Std.HashMap (Nat × Bool × KExpr) Nat := {}

abbrev WM := StateT WState CM
/-- An entry's walk: its nodes' data, by ordinal. -/
abbrev EM := StateT (Array Node) WM

/-- Bounds the walk's depth (the recursion is structural on it). -/
def walkFuel : Nat := 1 <<< 24

/-- The record and its source differ: the record gets the undecided section. -/
def mismatch (what : String) : EM α :=
  throw (.internal s!"binder data: the record and its source differ at {what}")

private def reserve : EM Nat :=
  modifyGet fun nodes => (nodes.size, nodes.push (.binder none))

private def setNode (ord : Nat) (n : Node) : EM Unit :=
  modify fun nodes => nodes.set! ord n

/-- The variant of entry `n` for the node list `nodes`. -/
private def variantOf (n : Nat) (nodes : Array Node) : WM Nat :=
  -- one update of the state, so that its tables change in place
  modifyGet fun st =>
    let table := st.variants.getD n {}
    match table[nodes]? with
    | some v => (v, st)
    | none =>
      let v := table.size
      (v, { st with variants := st.variants.insert n (table.insert nodes v)
                    blocks := st.blocks.push ⟨1, n, v, nodes⟩ })

/-- IxCK's datum of a run whose annotated opened leaf is `leaf` at `depth`
(`annotPwPiI` for a ∀ run, `annotPwLamI` for a λ run); `none` where IxCK's
function fails. -/
def datum (cx : Cx) (pi : Bool) (depth : Nat) (leaf : KExpr) : EM (Option PropWhen) := do
  let act : CM PropWhen :=
    if pi then Ix.Kernel.Cached.annotPwPiI cx.core cx.fe depth leaf
    else Ix.Kernel.Cached.annotPwLamI cx.core cx.fe depth leaf
  let res ← (tryCatch (some <$> act) (fun _ => pure none) : CM (Option PropWhen))
  pure res

/-- A run of binders of one kind in both trees: each binder's domain in the
record and in the source, and its metadata (the default modes: kernel terms
carry none); then both bodies. -/
def binderRun (pi : Bool) : Ixon.Expr → KExpr → Array (Ixon.Expr × KExpr × BinderMeta) →
    Ixon.Expr × KExpr × Array (Ixon.Expr × KExpr × BinderMeta)
  | e@(.lam t b), x@(.lam ty body _), acc =>
    if pi then (e, x, acc) else binderRun pi b body (acc.push (t, ty, BinderMeta.leanNever))
  | e@(.all t b), x@(.forallE ty body _), acc =>
    if pi then binderRun pi b body (acc.push (t, ty, BinderMeta.leanNever)) else (e, x, acc)
  | e, x, acc => (e, x, acc)

/-- What the walk knows of the type `T` of the term it walks: the zero-ness of
`T`'s sort (`pw`), the datum of a λ-run at `T` where IxCK's datum function
fails. A λ's codomain sort has the zero-ness of the sort of the λ's own type
(the zero-ness of `imax u v` is that of `v`), so `pw` is the datum of every λ
of a run at `T`, and it passes unchanged to the run's body, to a `let`'s body
and into a share. A theorem's value has `pw = always`; a `let`'s value has its
declared type's. -/
structure Expect where
  pw : Option PropWhen := none
  deriving Inhabited

/-- The zero-ness of the sort of `t`, an annotated type at `depth` (IxCK's
`annotPwPiI`); `none` where IxCK's function fails. -/
def sortPwC (cx : Cx) (depth : Nat) (t : KExpr) : CM (Option PropWhen) :=
  tryCatch (some <$> Ix.Kernel.Cached.annotPwPiI cx.core cx.fe depth t) (fun _ => pure none)

/-- The walk of one entry's tree `e` beside its source `x`, under `ctx`
(innermost first) at binder depth `depth`, knowing `ex` of its type: the
annotated opened term, and whether anything in it is undecided. Every numbered
node of `e` gets its datum at its ordinal. -/
def walk : Nat → Cx → List KExpr → Nat → Expect → Ixon.Expr → KExpr → EM (KExpr × Bool)
  | 0, _, _, _, _, _, _ => mismatch "the walk's depth bound"
  | fuel + 1, cx, ctx, depth, ex, e, x =>
    match e, x with
    | .var i, _ =>
      match ctx[i.toNat]? with
      | some v => pure (v, false)
      | none => mismatch "a loose variable"
    | .app f a, .app xf xa => do
      let (f', bf) ← walk fuel cx ctx depth {} f xf
      let (a', ba) ← walk fuel cx ctx depth {} a xa
      pure (.app f' a', bf || ba)
    | .lam .., .lam .. | .all .., .forallE .. => do
      let pi := e matches .all ..
      let (leafE, leafX, bs) := binderRun pi e x #[]
      let mut inner := ctx
      let mut ords : Array Nat := #[]
      let mut stk : List (Ix.Kernel.Cached.AnnotBinderEntry .source) := []
      let mut bad := false
      for h : j in [:bs.size] do
        let (t, ty, mb) := bs[j]
        ords := ords.push (← reserve)
        let (t', bt) ← walk fuel cx inner (depth + j) {} t ty
        bad := bad || bt
        inner := .fvar (depth + j) t' :: inner
        stk := (t', mb) :: stk
      let k := bs.size
      let leafEx : Expect := { pw := if !pi then ex.pw else none }
      let (leaf', bl) ← walk fuel cx inner (depth + k) leafEx leafE leafX
      let pw? ← datum cx pi (depth + k) leaf'
      let pw? := if pw?.isSome || pi then pw? else ex.pw
      let undecided := bad || bl || pw?.isNone
      let node : Node := if undecided then .undecided else cx.nodeOf (pw?.getD .never)
      for ord in ords do setNode ord node
      let mk : KExpr → KExpr → BinderMeta → KExpr :=
        if pi then fun ty b mb => .forallE ty b mb else fun ty b mb => .lam ty b mb
      let out ← (Ix.Kernel.Cached.annotateBindersOutI mk depth (some (pw?.getD .never)) stk (k - 1)
        (leaf'.abstractRangeC depth k) : CM KExpr)
      pure (out, undecided)
    | .letE _ _ t v b, .letE ty val body _ => do
      -- IxCK annotates the type and the value, then the body with the value
      -- transparent (its ζ-reduct)
      let (t', bt) ← walk fuel cx ctx depth {} t ty
      let vex : Expect ← if !bt then do
          let p ← (sortPwC cx depth t' : CM (Option PropWhen))
          pure { pw := p }
        else pure {}
      let (v', bv) ← walk fuel cx ctx depth vex v val
      let (b', bb) ← walk fuel cx (v' :: ctx) depth ex b body
      pure (b', bt || bv || bb)
    | .prj _ _ v, .proj k i xv => do
      let (v', bv) ← walk fuel cx ctx depth {} v xv
      pure (.proj k i v', bv)
    | .share n, _ => do
      let ord ← reserve
      let n := n.toNat
      let usedVals := extractUsedMask ctx (cx.usedMasks.getD n 0)
      let key := (n, cx.large, usedVals, ex.pw, x)
      let hit? ← modifyGetThe WState fun st => (st.memo[key]?, st)
      let (e', variant, bad) ← match hit? with
        | some r => pure r
        | none => do
          let some entry := cx.sharing[n]? | mismatch "a share"
          let ((e', bad), nodes) ← ((walk fuel cx ctx depth { pw := ex.pw } entry x).run #[] :
            WM ((KExpr × Bool) × Array Node))
          let variant ← variantOf n nodes
          modifyThe WState fun st => { st with memo := st.memo.insert key (e', variant, bad) }
          pure (e', variant, bad)
      setNode ord (.share variant)
      pure (e', bad)
    | .sort _, .sort _ | .ref .., .const .. | .recur .., .const .. | .str _, .lit _
    | .nat _, .lit _ => pure (x, false)
    | _, _ => mismatch "a node"

/-- The walk of one entry's tree `e` beside `k`, a term phase A annotated and
stored (IxCK's annotation of the same source): every numbered node of `e` gets
the datum `k` carries at its place, and nothing is inferred. A node where the
trees differ is a mismatch, and so is a `let` (the annotation ζ-reduces it, so
its type's and value's data are not in `k`): the root is then walked by
`walk`. -/
def walkStored : Nat → Cx → Ixon.Expr → KExpr → EM Unit
  | 0, _, _, _ => mismatch "the stored walk's depth bound"
  | fuel + 1, cx, e, k =>
    match e, k with
    | .var _, .bvar _ => pure ()
    | .app f a, .app kf ka => do
      walkStored fuel cx f kf
      walkStored fuel cx a ka
    | .lam t b, .lam ty body mb | .all t b, .forallE ty body mb => do
      let ord ← reserve
      setNode ord (cx.nodeOf mb.pw)
      walkStored fuel cx t ty
      walkStored fuel cx b body
    | .prj _ _ v, .proj _ _ kv => walkStored fuel cx v kv
    | .share n, _ => do
      let ord ← reserve
      let n := n.toNat
      let key := (n, cx.large, k)
      let hitS ← modifyGetThe WState fun st => (st.memoS[key]?, st)
      let variant ← match hitS with
        | some v => pure v
        | none => do
          let some entry := cx.sharing[n]? | mismatch "a share"
          let ((), nodes) ← ((walkStored fuel cx entry k).run #[] : WM (Unit × Array Node))
          let v ← variantOf n nodes
          modifyThe WState fun st => { st with memoS := st.memoS.insert key v }
          pure v
      setNode ord (.share variant)
    | .sort _, .sort _ | .ref .., .const .. | .recur .., .const .. | .str _, .lit _
    | .nat _, .lit _ => pure ()
    | _, _ =>
      let tag (e : Ixon.Expr) : String := match e with
        | .var _ => "var" | .app .. => "app" | .lam .. => "lam" | .all .. => "all"
        | .letE .. => "let" | .prj .. => "prj" | .share _ => "share" | .sort _ => "sort"
        | .ref .. => "ref" | .recur .. => "recur" | .str _ => "str" | .nat _ => "nat"
      let ktag : String := match k with
        | .bvar _ => "bvar" | .fvar .. => "fvar" | .app .. => "app" | .lam .. => "lam"
        | .forallE .. => "forall" | .letE .. => "let" | .proj .. => "proj" | .sort _ => "sort"
        | .const .. => "const" | .lit _ => "lit"
      mismatch s!"a node of the stored term (record {tag e}, stored {ktag})"

/-! ## A record's sources -/

/-- Whether a member of `c` is unsafe or partial (`Ix.CompileM.unsafeOrPartial`). -/
def unsafeOrPartial (c : Ixon.Constant) : Bool :=
  Ix.CompileM.unsafeOrPartial c

/-- For each root of `c` (`IxVM.PwHints.roots`' order), whether it is a
theorem's value. -/
def thmValues (c : Ixon.Constant) : Array Bool :=
  let ofDefn (d : Ixon.Definition) : Array Bool :=
    #[false, match d.kind with | .thm => true | _ => false]
  let ofMember : Ixon.MutConst → Array Bool
    | .defn d => ofDefn d
    | .indc i => Array.replicate (1 + i.ctors.size) false
    | .recr r => Array.replicate (1 + r.rules.size) false
  match c.info with
  | .defn d => ofDefn d
  | .axio _ | .quot _ => #[false]
  | .recr r => Array.replicate (1 + r.rules.size) false
  | .muts ms => ms.foldl (init := #[]) fun acc m => acc ++ ofMember m
  | _ => #[]

/-- The block's members, as the record lists them. -/
def members (c : Ixon.Constant) : Array (Ixon.MutConst ⊕ Ixon.ConstantInfo) :=
  match c.info with
  | .muts ms => ms.map .inl
  | info => #[.inr info]

/-- A source constant's root terms with their numberings, in section order, when
its kind is the record member's. -/
def sourceItems (find : Ix.Name → Option Ix.ConstantInfo) (ci : Ix.ConstantInfo) :
    Ixon.MutConst ⊕ Ixon.ConstantInfo → Option (Array (Numbering × Ix.Expr))
  | .inl (.defn _) | .inr (.defn _) =>
    let σ : Numbering := ⟨ci.getCnst.levelParams, false⟩
    match ci with
    | .defnInfo d => some #[(σ, d.cnst.type), (σ, d.value)]
    | .thmInfo t => some #[(σ, t.cnst.type), (σ, t.value)]
    | .opaqueInfo o => some #[(σ, o.cnst.type), (σ, o.value)]
    | _ => none
  | .inr (.axio _) => match ci with
    | .axiomInfo a => some #[(⟨a.cnst.levelParams, false⟩, a.cnst.type)]
    | _ => none
  | .inr (.quot _) => match ci with
    | .quotInfo q => some #[(⟨q.cnst.levelParams, false⟩, q.cnst.type)]
    | _ => none
  | .inl (.recr r) | .inr (.recr r) => match ci with
    | .recInfo v => do
      guard (v.rules.size == r.rules.size)
      let indLevels := match v.all[0]?.bind find with
        | some (.inductInfo i) => i.cnst.levelParams.size
        | _ => v.cnst.levelParams.size
      let σ : Numbering := ⟨v.cnst.levelParams, v.cnst.levelParams.size == indLevels + 1⟩
      some (#[(σ, v.cnst.type)] ++ v.rules.map ((σ, ·.rhs)))
    | _ => none
  | .inl (.indc i) => match ci with
    | .inductInfo v => do
      let σ : Numbering := ⟨v.cnst.levelParams, false⟩
      let ctors ← v.ctors.mapM fun n => match find n with
        | some (.ctorInfo k) => some (⟨k.cnst.levelParams, false⟩, k.cnst.type)
        | _ => none
      guard (ctors.size == i.ctors.size)
      some (#[(σ, v.cnst.type)] ++ ctors)
    | _ => none
  | _ => none

/-- The terms phase A annotated and stored for a record member's roots, in
section order, where it certainly annotated them: a definition's type and value
(not a pinned `Nat` operation's, which the ordinary step installs), a theorem's
and an opaque's type, an axiom's type. `none` elsewhere: a theorem's value is
stored raw, and blocks and quotients are walked. -/
def storedItems (fe : FEnv .source) (n : Ix.Name) :
    Ixon.MutConst ⊕ Ixon.ConstantInfo → Array (Option KExpr)
  | .inl (.defn _) | .inr (.defn _) =>
    let key := ingressKey n
    match fe.find? key with
    | some (.defnInfo cv v _) =>
      if Ix.Kernel.natOpNames.contains key || Ix.Kernel.natDivModNames.contains key then #[none, none]
      else #[some cv.type, some v]
    | some (.thmInfo cv _) => #[some cv.type, none]
    | some (.axiomInfo cv) => #[some cv.type, none]
    | _ => #[none, none]
  | .inr (.axio _) => match fe.find? (ingressKey n) with
    | some (.axiomInfo cv) => #[some cv.type]
    | _ => #[none]
  | .inl (.recr r) | .inr (.recr r) => Array.replicate (1 + r.rules.size) none
  | .inl (.indc i) => Array.replicate (1 + i.ctors.size) none
  | .inr (.quot _) => #[none]
  | .inr _ => #[]

/-- The sources of a record's roots, from its members' sources (`extra` first,
then the compile's input): each root's Lean term with the numbering of its level
parameters, converted (`convertRoot`) only where the root is walked. -/
def sourceRoots (env : Ix.Environment) (extra : Array (Ix.Name × Ix.ConstantInfo))
    (names : Array Ix.Name) (c : Ixon.Constant) : Option (Array (Numbering × Ix.Expr)) := do
  let ms := members c
  guard (ms.size == names.size)
  let find (n : Ix.Name) : Option Ix.ConstantInfo :=
    ((extra.find? (·.1 == n)).map (·.2)).orElse fun _ => env.get? n
  let mut items : Array (Numbering × Ix.Expr) := #[]
  for (m, n) in ms.zip names do
    let ci ← find n
    items := items ++ (← sourceItems find ci m)
  guard (items.size == (IxVM.PwHints.roots c).size)
  return items

/-- A root's Source term (the Lean source converted as the ingress converts it), its
levels in the compiler's canonical form, as the install's declarations carry them
(`Ix.LeanIngress.canonDecl`), over its constant's own level parameters. Converted
only for a root that is walked. -/
def convertRoot (σ : Numbering) (e : Ix.Expr) : Option KExpr := do
  let xs ← (exprsOf #[(σ, e)]).toOption
  let x ← xs[0]?
  pure ((canonExprM σ.params x).run' {})

/-! ## The annotator -/

/-- **The section of a block record**, from its members' sources: IxCK's pass
over each root beside its source, against the installed environment. -/
def annotateWalk (env : Ix.Environment) (k : Installed) (extra : Array (Ix.Name × Ix.ConstantInfo))
    (names : Array Ix.Name) (c : Ixon.Constant) : Array Ixon.BinderBlock :=
  let rs := IxVM.PwHints.roots c
  if rs.isEmpty then #[] else
  let find : Ix.Name → Option Ix.ConstantInfo := fun n =>
    ((extra.find? (·.1 == n)).map (·.2)).orElse fun _ => env.get? n
  let modeSec := Ix.Compile.BinderData.sourceModeSection find names c
  if unsafeOrPartial c then modeSec else
  match sourceRoots env extra names c with
  | none => modeSec
  | some items =>
    let cx0 : Cx := { fe := k.fe, core := k.core, sharing := c.sharing,
                      usedMasks := sharingUsedMasks c.sharing }
    let stored : Array (Option KExpr) :=
      ((members c).zip names).foldl (fun acc (m, n) => acc ++ storedItems k.fe n m) #[]
    let tys := IxVM.PwHints.valueTypes c
    let thms := thmValues c
    let act : WM (Array Block) := do
      let mut out := #[]
      -- each root's annotated term, where nothing in it is undecided
      let mut annotated : Array (Option KExpr) := #[]
      for h : i in [:rs.size] do
        let some (σ, src) := items[i]? | throw (.internal "binder data: a root without a source")
        let cx := { cx0 with large := σ.large, params := σ.names.size }
        -- the stored term's data where phase A annotated the root, else the walk
        let read : Option (Array Node) ← match stored[i]? with
          | some (some kx) =>
            tryCatch (do
                let ((), nodes) ← (walkStored walkFuel cx rs[i] kx).run #[]
                pure (some nodes))
              (fun _ => pure none)
          | _ => pure none
        let ex : Expect ← match tys[i]? with
          | some (some j) =>
            if thms[i]?.getD false then pure { pw := some (PropWhen.ifAllZero []) }
            else match annotated[j]?.join with
              | some t => do
                let p ← (sortPwC cx 0 t : CM (Option PropWhen))
                pure { pw := p }
              | none => pure {}
          | _ => pure {}
        let (nodes, kx?) ← match read, stored[i]? with
          | some nodes, some kx => pure (nodes, kx)
          | _, _ => do
            let some x := convertRoot σ src | throw (.internal "binder data: a root's source does not convert")
            let ((kx, bad), nodes) ← (walk walkFuel cx [] 0 ex rs[i] x).run #[]
            pure (nodes, if bad then none else some kx)
        annotated := annotated.push kx?
        out := out.push ⟨0, i, 0, nodes⟩
      return out
    match (act.run {}).run {} with
    | .ok ((roots, st), _) =>
      match Ix.Compile.BinderData.sectionOf { c with binders := modeSec } (roots ++ st.blocks) with
      | .ok s => s
      | .error _ => modeSec
    | .error _ => modeSec

/-- **The section of a block record**: read off its members' sources (from
`extra`, then the compile's input `env`) where every binder shows its datum
(`Ix.Compile.BinderRead`), else IxCK's pass over each root beside its source
(`annotateWalk`) against the installed input, which only such a record waits
for (`installed`, `installTask`). Where the install failed, such a record
carries the undecided section with any source modes preserved. -/
def annotate (env : Ix.Environment) (installed : Task (Except String Installed))
    (extra : Array (Ix.Name × Ix.ConstantInfo)) (names : Array Ix.Name)
    (c : Ixon.Constant) : Array Ixon.BinderBlock :=
  if (IxVM.PwHints.roots c).isEmpty then #[] else
  let find : Ix.Compile.BinderRead.Find := fun n =>
    ((extra.find? (·.1 == n)).map (·.2)).orElse fun _ => env.get? n
  if unsafeOrPartial c then Ix.Compile.BinderData.sourceModeSection find names c else
  match Ix.Compile.BinderRead.section? find names c with
  | some s => s
  | none =>
    match installed.get with
    | .ok k => annotateWalk env k extra names c
    | .error _ => Ix.Compile.BinderData.sourceModeSection find names c

/-- **The annotator of a compile** over its input `env` and the install of it
(`installTask`). -/
def annotator (env : Ix.Environment) (installed : Task (Except String Installed)) :
    Ix.BinderAnnotator :=
  { run := annotate env installed }

/-- The safe records of `env` whose section has an undecided binder, by address. -/
def undecidedSafe (env : Ixon.Env) (workers : Nat := 32) : Array Address :=
  let records : Array (Address × Ixon.LazyConstant) := env.consts.toArray
  (Ix.Compile.Parallel.map (max workers 1) (fun (a, lc) =>
    match lc.get? with
    | some c =>
      if !unsafeOrPartial c && c.binders.any (·.nodes.any (·.isUndecided)) then some a else none
    | none => none) records).filterMap id

end Ix.Compile.KernelAnnotate

end
