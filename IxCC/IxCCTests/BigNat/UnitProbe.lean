import IxCC.Recheck.Rc.Produce
import IxCC.Fir.ShapeInfer
import IxCC.Fir.Print
import IxCC.Src.AutoHints
import IxCC.Anf.Budget
import IxCC.BigNat.NatEntry

/-! # `bignat-unit-probe`: the arithmetic library as a unit through the certified front half

Design note `plans/ONE-PIPELINE.md`, sections 4.4 and 4.5; hand-off K4/K5, Phase 2 step 0.

The library unit is the closure of the entries over `Nat` (`IxCC.BigNat.NatEntry.*`, the roots).
This program

1. **freezes** it (`freeze IX DIR`): `ix compile` of `IxCC/BigNat/NatEntry.lean` with those roots,
   the unfolding equations and the word equations, the named closure, as
   `IxCC.BigNat.Bootstrap.freezeClosure` runs it (`compileNamedArgs`) but with the entries over
   `Nat` as roots: `DIR/natlib.ixe` and `DIR/natlib.equations.json` (`ix/compile-equations/2`);
2. **probes** it (`probe DIR`): the closure through the certified route's front half exactly as
   `ixcc compile --rc on` runs it (`Src.AutoHints.normalizeEquationsJson`, `Recheck.ingress`,
   `Recheck.Config.forInput`, then `Recheck.RcReplay.produceFir`: the table, the relevance
   oracle, admission, erasure, the middle end with its budgets, the closures step, `Fir.lower`
   and the sink), first with the middle end's inline retry and, if that fails, without it (as
   `Cli.withRetry`); then the Anf budget numbers of every middle-end stage, and the shape
   certificate: the untrusted producer (`Fir.ShapeInfer.infer`) and the proved checker
   (`Fir.Shape.check`, sound by `Fir.Proof.Shape.checkSound`).

It reports, for the whole unit and (with `--per-entry`) for each entry alone:

* the front half: the `Fir` program, or the stage, code and message of the refusal;
* the Anf budgets (design 4.5, risk R8): per middle-end stage the globals, the program's nodes,
  the largest global's nodes and the back end's work (`Anf.backWork`) against `maxProgramNodes`,
  `maxGlobalNodes` and `maxBackWork`;
* the shapes: accept or the first refusal per root, every refused function, and the two patterns
  that broke the side path's `Fir.Rep.inferWithArrays` (hand-off section 1): a join-point parameter
  fed only by literals and used by a word operation, and a word stored in a constructor field
  that other constructions fill with a `Nat`.

It exits 1 when the unit does not reach `Fir`, when the checker refuses the producer's
certificate, or when the trivial certificate is refused. It is the start of the unit's native-link
test (design `nat-link`), which CI lacks (hand-off section 1, "Why CI missed it").

Run from the `IxCC` package root (so that `ix` finds the package's build):

    lake exe bignat-unit-probe freeze ../.lake/build/bin/ix plans/natlib
    lake exe bignat-unit-probe probe plans/natlib [--per-entry] [--dump FILE]
-/

namespace IxCCTests.BigNat.UnitProbe

open IxCC IxCC.Shape IxCC.Fir.ShapeInfer System Lean
open IxCC.Fir (Var FunId JoinId Arg Rhs Code Alt)

/-- The roots: the entries over `Nat`. -/
def entries : List String := IxCC.BigNat.NatEntry.entryConstNames

def closureFile (dir : FilePath) : FilePath := dir / "natlib.ixe"
def equationsFile (dir : FilePath) : FilePath := dir / "natlib.equations.json"

/-! ## Freezing -/

/-- `ix compile` of the entries' closure (the named closure, the unfolding equations and the word
equations), the arguments of `Bootstrap.compileNamedArgs` with the entries over `Nat`. -/
def freezeArgs (dir : FilePath) (arrays : Bool := false) : Array String :=
  #[ "compile", "--no-build"
   , "--consts", ",".intercalate entries
   , "--equations", "--equations-out", (equationsFile dir).toString
   , "--word-equations" ] ++
  (if arrays then #["--array-equations"] else #[]) ++
  #[ "--out", (closureFile dir).toString
   , "IxCC/BigNat/NatEntry.lean" ]

def freeze (ix dir : FilePath) (arrays : Bool := false) : IO UInt32 := do
  IO.FS.createDirAll dir
  let dir ← IO.FS.realPath dir
  let ix ← IO.FS.realPath ix
  let version ← IO.Process.output { cmd := ix.toString, args := #["--version"] }
  let t0 ← IO.monoMsNow
  let out ← IO.Process.output { cmd := ix.toString, args := freezeArgs dir arrays }
  let t1 ← IO.monoMsNow
  IO.FS.writeFile (dir / "freeze.log") (out.stdout ++ out.stderr)
  unless out.exitCode == 0 do
    let tail := String.ofList (out.stderr.toList.reverse.take 2000).reverse
    IO.println s!"freeze: ix exited {out.exitCode} (log {dir / "freeze.log"})\n{tail}"
    return 1
  let bytes ← IO.FS.readBinFile (closureFile dir)
  IO.println s!"freeze: ix {version.stdout.trimAscii.toString} froze {entries.length} roots in {t1 - t0} ms: \
    {closureFile dir} ({bytes.size} B), {equationsFile dir}"
  return 0

/-! ## Names (diagnostics only, from the closure's metadata) -/

structure Names where
  ofCId : Std.HashMap Nat String := {}

def Names.build (env : Ixon.V3.Env) (src : Src.Program) : Names := Id.run do
  let named := (Src.AutoHints.extractNamedMap env).toOption.getD {}
  let mut byAddr : Std.HashMap Ixon.Address Nat := {}
  for c in List.range src.size do
    if let some e := src.entry? c then byAddr := byAddr.insert e.addr c
  let mut ofCId : Std.HashMap Nat String := {}
  for (nm, a) in named.toList do
    if let some c := byAddr[a]? then
      ofCId := match ofCId[c]? with
        | some prev => if nm.length < prev.length then ofCId.insert c nm else ofCId
        | none => ofCId.insert c nm
  return { ofCId }

def Names.cid (n : Names) (c : Nat) : String := (n.ofCId[c]?).getD s!"#{c}"

def Names.key (n : Names) : Key.CtorKey → String
  | .src c => n.cid c
  | k => Fir.renderKey k

/-- The constant a global key is made from, if any (`fuel` bounds the nesting). -/
def baseConst : Nat → Key.GKey → Option Nat
  | 0, _ => none
  | _ + 1, .const c _ | _ + 1, .byName c _ | _ + 1, .recStar c _ => some c
  | fuel + 1, .spec g _ | fuel + 1, .worker g _ | fuel + 1, .lam g _ | fuel + 1, .entry g _ =>
    baseConst fuel g
  | _ + 1, .wrapper _ _ | _ + 1, .dispatch _ => none

def Names.fn (n : Names) (P : Fir.Program) (f : FunId) : String :=
  match P.fun? f with
  | some fd =>
    match baseConst 64 fd.key with
    | some c => s!"f{f} [{fd.key.render}: {n.cid c}]"
    | none => s!"f{f} [{fd.key.render}]"
  | none => s!"f{f}"

/-! ## The front half -/

/-- What one run of the front half gives. -/
structure Front where
  roots : List String
  inp : Recheck.Input
  produced : Recheck.RcReplay.ProducedFir
  retry : Bool
  ms : Nat

/-- Middle-end numbers of one program: globals, nodes, the largest global's nodes, `backWork`. -/
structure AnfStats where
  globals : Nat
  nodes : Nat
  maxGlobal : Nat
  backWork : Nat

def anfStats (P : Anf.Program) : AnfStats :=
  let ns := P.globalList.map fun (_, gd) => gd.body.nodesUpTo Anf.maxProgramNodes
  { globals := P.globalList.length, nodes := ns.foldl (· + ·) 0, maxGlobal := ns.foldl max 0
    backWork := Anf.backWork P }

def AnfStats.render (s : AnfStats) : String :=
  s!"{s.globals} globals, {s.nodes} nodes (budget {Anf.maxProgramNodes}), largest global \
    {s.maxGlobal} (budget {Anf.maxGlobalNodes}), back-end work {s.backWork} \
    (budget {Anf.maxBackWork}, {s.backWork * 1000 / Anf.maxBackWork}‰)"

/-- `ixcc compile --rc on`'s ingress and front half on the chosen roots: with the middle end's
inline retry and, if that fails at any stage, without it. -/
def front (bytes : ByteArray) (eqs : Json) (roots : List String) (arrays : Bool := false) :
    IO (Except (List String) Front) := do
  let t0 ← IO.monoMsNow
  let env ← match Ixon.V3.decodeAnonymousEnv bytes with
    | .ok e => pure e
    | .error m => return .error [s!"ingress: decode: {m}"]
  let k1 ← match Src.AutoHints.normalizeEquationsJson env eqs roots with
    | .ok (k1, _) => pure k1
    | .error m => return .error [s!"ingress: hints: {m}"]
  let inp ← match Recheck.ingress bytes k1 [] with
    | .ok i => pure i
    | .error e => return .error [e.render]
  let t1 ← IO.monoMsNow
  let cfg := Recheck.Config.forInput { table := { arrays } } inp
  -- with arrays on, the unified producer (`Fir.lowerArr`; identical to `produceFir` on an
  -- array-free program), as `compileRc`'s array route runs it
  let produce := if arrays then Recheck.RcReplay.produceFirUnified else Recheck.RcReplay.produceFir
  match produce cfg inp with
  | .ok p =>
    let t2 ← IO.monoMsNow
    IO.println s!"  ingress {t1 - t0} ms, front half (with the inline retry) {t2 - t1} ms"
    return .ok { roots, inp, produced := p, retry := true, ms := t2 - t1 }
  | .error e1 =>
    let t2 ← IO.monoMsNow
    IO.println s!"  ingress {t1 - t0} ms; with the inline retry the front half refuses after \
      {t2 - t1} ms: {e1.render}"
    match produce cfg.noRetry inp with
    | .ok p =>
      let t3 ← IO.monoMsNow
      IO.println s!"  without the inline retry: {t3 - t2} ms"
      return .ok { roots, inp, produced := p, retry := false, ms := t3 - t2 }
    | .error e2 =>
      return .error [s!"with the inline retry: {e1.render}", s!"without it: {e2.render}"]

/-! ## Walking `Fir` code -/

/-- What a body contains. -/
structure Sites where
  jps : List (JoinId × List Var) := []
  jmps : List (JoinId × List Arg) := []
  binds : List (Var × Rhs) := []
  tcalls : List (FunId × List Arg) := []
  rets : List Arg := []

mutual

def sitesCode : Code → Sites → Sites
  | .bind x r k, s => sitesCode k { s with binds := (x, r) :: s.binds }
  | .jp j ps _ b k, s => sitesCode k (sitesCode b { s with jps := (j, ps) :: s.jps })
  | .jmp j as, s => { s with jmps := (j, as) :: s.jmps }
  | .case _ alts d, s => sitesOpt d (sitesAlts alts s)
  | .ret a, s => { s with rets := a :: s.rets }
  | .tcall g as, s => { s with tcalls := (g, as) :: s.tcalls }
  | .trap, s => s

def sitesAlts : List Alt → Sites → Sites
  | [], s => s
  | .mk _ b :: rest, s => sitesAlts rest (sitesCode b s)

def sitesOpt : Option Code → Sites → Sites
  | none, s => s
  | some b, s => sitesCode b s

end

def sitesOf (fd : Fir.Fun) : Sites := sitesCode fd.body {}

def mentions (x : Var) (as : List Arg) : List Nat :=
  (as.zipIdx.filter fun (a, _) => a == .var x).map (·.2)

/-- A function whose body is one word operation on its parameters, returned: what the middle end
leaves of an unsaturated word head (`GKey.wrapper (.word …)`). -/
def wordWrapper? (fd : Fir.Fun) : Option Lam.Prim :=
  match fd.body with
  | .bind x (.prim op@(.word _ _) _) (.ret (.var y)) => if x == y then some op else none
  | _ => none

/-- Variables bound by a word operation, or by a call of a word wrapper. -/
def wordVars (P : Fir.Program) (s : Sites) : List Var :=
  s.binds.filterMap fun (x, r) =>
    match r with
    | .prim (.word _ _) _ => some x
    | .call g _ => if ((P.fun? g).bind wordWrapper?).isSome then some x else none
    | _ => none

/-! ## The shape report -/

def isWordBound (b : Nat) : Bool := b == 2 ^ 8 || b == 2 ^ 16 || b == 2 ^ 32 || b == 2 ^ 64

structure Verdict where
  ok : Bool := true
  lines : Array String := #[]

def Verdict.say (v : Verdict) (s : String) : Verdict := { v with lines := v.lines.push s }
def Verdict.fail (v : Verdict) (s : String) : Verdict := { v with ok := false, lines := v.lines.push s }

/-- Pattern 1: join-point parameters every jump fills with a literal, and what uses them. -/
def literalCarries (n : Names) (P : Fir.Program) (cert : Fir.Shape.ShapeCert) : Array String := Id.run do
  let mut out := #[]
  for (f, fd) in P.funList do
    let s := sitesOf fd
    let fs := cert.fn f
    for (j, ps) in s.jps do
      let jumps := (s.jmps.filter (·.1 == j)).map (·.2)
      for (p, i) in ps.zipIdx do
        let args := jumps.filterMap (·[i]?)
        let lits := args.filterMap fun
          | .lit (.nat k) => some k
          | _ => none
        unless !args.isEmpty && lits.length == args.length do continue
        -- the uses of `p` in a primitive or a call
        let mut uses : Array String := #[]
        let mut wordUse := false
        for (x, r) in s.binds do
          match r with
          | .prim op as =>
            unless (mentions p as).isEmpty do
              if op.isWord then wordUse := true
              uses := uses.push s!"v{x} := {op.name} (operand at {render (Fir.Shape.argShape fs (.var p))}, \
                result v{x} : {render (fs.var x)})"
          | .call g as =>
            for k in mentions p as do
              let callee := cert.fn g
              let wrapped := (P.fun? g).bind wordWrapper?
              if wrapped.isSome then wordUse := true
              let w := (wrapped.map fun op => s!" = {op.name}").getD ""
              uses := uses.push s!"v{x} := call {n.fn P g}{w} (argument {k}: callee parameter \
                {render ((callee.params[k]?).getD .any)})"
          | _ => pure ()
        for (g, as) in s.tcalls do
          for k in mentions p as do
            if ((P.fun? g).bind wordWrapper?).isSome then wordUse := true
            uses := uses.push s!"tcall {n.fn P g} (argument {k}: callee parameter \
              {render (((cert.fn g).params[k]?).getD .any)})"
        if wordUse then
          out := out.push s!"{n.fn P f}: join point j{j} parameter v{p} (position {i}), filled by \
            {lits.eraseDups} only, has shape {render (fs.var p)}; declared {((fs.join j).map render)}; \
            the function {if Fir.Shape.funOk P cert f fd then "checks" else "is REFUSED"}; uses: {uses.toList}"
  return out

/-- Pattern 2: constructor fields some constructions fill with a word and others with a `Nat`. -/
def mixedFields (n : Names) (P : Fir.Program) (cert : Fir.Shape.ShapeCert) : Array String := Id.run do
  -- (key, field) ↦ (word sites, other sites, the shapes seen)
  let mut tab : List ((Key.CtorKey × Nat) × (Nat × Nat × List String × List FunId)) := []
  for (f, fd) in P.funList do
    let s := sitesOf fd
    let fs := cert.fn f
    let words := wordVars P s
    for (_, r) in s.binds do
      if let .ctor c as := r then
        for (a, i) in as.zipIdx do
          let isWord := match a with
            | .var y => words.contains y
            | _ => false
          let sh := render (Fir.Shape.argShape fs a)
          let k := (c.key, i)
          let cur := ((tab.find? (·.1 == k)).map (·.2)).getD (0, 0, [], [])
          let upd := (if isWord then cur.1 + 1 else cur.1, if isWord then cur.2.1 else cur.2.1 + 1,
            (cur.2.2.1 ++ [sh]).eraseDups, (cur.2.2.2 ++ [f]).eraseDups)
          tab := (k, upd) :: tab.filter (·.1 != k)
  let mut out := #[]
  for ((key, i), (w, o, shapes, fns)) in tab.reverse do
    unless w > 0 && o > 0 do continue
    -- the table's field shape, and the projections of the field and the functions holding them
    let fieldShape := cert.datas.findSome? fun D =>
      (D.ctors.find? (·.1 == key)).bind fun (_, fl) => fl[i]?
    let mut projs : Array String := #[]
    for (f, fd) in P.funList do
      let s := sitesOf fd
      for (x, r) in s.binds do
        if let .proj y c j := r then
          if c == key && j == i then
            let users := s.binds.filterMap fun (z, r') =>
              match r' with
              | .prim op as => if (mentions x as).isEmpty then none else some s!"v{z} := {op.name}"
              | .call g as => if (mentions x as).isEmpty then none else some s!"v{z} := call f{g}"
              | _ => none
            projs := projs.push s!"{n.fn P f} v{x} := v{y}.{j} : {render ((cert.fn f).var x)} \
              (source v{y} : {render ((cert.fn f).var y)}; the function \
              {if Fir.Shape.funOk P cert f fd then "checks" else "is REFUSED"}; used by {users})"
    let verdictOf := fun (f : FunId) => match P.fun? f with
      | some fd => if Fir.Shape.funOk P cert f fd then "checks" else "REFUSED"
      | none => "?"
    let builders := fns.map fun f => s!"{n.fn P f} {verdictOf f}"
    out := out.push s!"{n.key key} field {i}: {w} constructions with a word, {o} with another \
      value; argument shapes {shapes}; table field shape {(fieldShape.map render).getD "none (no entry)"}; \
      built in {builders}; projections: {projs.toList}"
  return out

/-- How precise the producer is on words: variables bound by a word operation (or a wrapper call)
whose shape is a bound of at most `2^64`, against all such variables; and the word wrappers'
parameter and result shapes. -/
def wordPrecision (n : Names) (P : Fir.Program) (cert : Fir.Shape.ShapeCert) : Array String := Id.run do
  let mut total := 0
  let mut precise := 0
  let mut wrappers := #[]
  for (f, fd) in P.funList do
    let s := sitesOf fd
    let fs := cert.fn f
    for x in wordVars P s do
      total := total + 1
      if (fs.var x).le (.natLt (2 ^ 64)) then precise := precise + 1
    if let some op := wordWrapper? fd then
      wrappers := wrappers.push s!"{n.fn P f} = {op.name}: {fs.params.map render} -> {render fs.ret}"
  return #[s!"word-bound variables with a shape at most nat<2^64: {precise} of {total}"] ++
    wrappers.map (s!"word wrapper {·}")

/-- The inductive of a source constructor (the producer's `Config.indOf`, as `tests-fir-shape`
gives it). -/
def indOfSrc (src : Src.Program) (c : Src.CId) : Option Src.CId :=
  match src.decl? c with
  | some (.ctor _ _ ind _ _ _ _) => some ind
  | _ => none

/-- The shape certificate of a front half's `Fir`: produced, checked, explained. -/
def shapes (n : Names) (P : Fir.Program) (src : Src.Program) (names : List String)
    (rootParam : Shape) : IO Verdict := do
  let mut v : Verdict := {}
  let t0 ← IO.monoMsNow
  let cert := infer P { indOf := indOfSrc src, rootParam }
  -- an effect that depends on the value, so the timing brackets its computation
  if cert.datas.length == 1000000007 then IO.println ""
  let t1 ← IO.monoMsNow
  let ok := Fir.Shape.check P cert
  if ok && cert.enums.length == 1000000007 then IO.println ""
  let t2 ← IO.monoMsNow
  let trivialOk := Fir.Shape.check P (trivial P)
  v := v.say s!"shapes (roots at {render rootParam}): {P.funList.length} functions, \
    {cert.datas.length} data entries, {cert.enums.length} enumerations; produced in {t1 - t0} ms, \
    checked in {t2 - t1} ms: {if ok then "ACCEPT" else "REFUSE"}; trivial certificate \
    {if trivialOk then "accepted" else "REFUSED"}"
  unless ok do v := v.fail "the checker refuses the producer's certificate"
  unless trivialOk do v := v.fail "the trivial certificate is refused"
  unless Fir.Shape.wfOk cert do v := v.fail "the data table lists a constructor twice"
  for (root, i) in P.exports.zipIdx do
    let fs := cert.fn root
    let name := (names[i]?).getD s!"root{i}"
    match whyRoot P cert root with
    | none =>
      let c := census P cert root
      v := v.say s!"  {name} ({n.fn P root}): accept {fs.params.map render} -> {render fs.ret}; \
        {(reachable P root).length} reachable functions; variables: nat {c.nat}, natLt {c.natLt}, \
        enum {c.enum}, data {c.data}, fn {c.fn}, other {c.other}"
    | some why => v := v.say s!"  {name} ({n.fn P root}): refuse: {why}"
  for (f, fd) in P.funList do
    if let some why := whyFun P cert f fd then v := v.say s!"  refused: {n.fn P f}: {why}"
  for D in cert.datas do
    v := v.say s!"  data {n.cid D.ind}: {D.ctors.map fun (k, fl) => s!"{n.key k} {fl.map render}"}"
  let carries := literalCarries n P cert
  v := v.say s!"  pattern 1 (a join parameter filled only by literals, used by a word operation): \
    {carries.size} found"
  for s in carries do v := v.say s!"    {s}"
  let mixed := mixedFields n P cert
  v := v.say s!"  pattern 2 (a constructor field filled with a word and with another value): \
    {mixed.size} found"
  for s in mixed do v := v.say s!"    {s}"
  for s in wordPrecision n P cert do v := v.say s!"  {s}"
  return v

/-! ## The probe -/

def renderStages (stages : List (String × Anf.Program)) : List String :=
  stages.map fun (name, A) => s!"    {name}: {(anfStats A).render}"

/-- With arrays on (bignat lane `nat-src`): the table's `arr` entries (the bound constants), and the
array primitives the unit's `Fir` applies, by name, with the functions whose source constant is
`IxCC.NatRep`'s (the representation primitives' reference bodies, when they are not bound). -/
def arrayCensus (n : Names) (src : Src.Program) (P : Fir.Program) : Array String := Id.run do
  let entries := src.table.resolve.toList.filterMap fun (c, r) =>
    match r with
    | .arr b _ => some s!"{b.leanName} ({n.cid c})"
    | _ => none
  let mut counts : List (String × Nat) := []
  for (_, fd) in P.funList do
    for (_, r) in (sitesOf fd).binds do
      if let .prim (.arr op) _ := r then
        let k := op.name
        let cur := ((counts.find? (·.1 == k)).map (·.2)).getD 0
        counts := (k, cur + 1) :: counts.filter (·.1 != k)
  let natRep := P.funList.filterMap fun (f, _) =>
    let s := n.fn P f
    if (s.splitOn "IxCC.NatRep").length > 1 then some s else none
  return #[s!"arr entries: {entries.length} {entries}",
    s!"array primitives applied in Fir: {counts.reverse}",
    s!"functions of IxCC.NatRep (reference bodies): {natRep.length} {natRep}"]

/-- With arrays on, when the front half refuses (bignat lane `nat-src`): the table alone, its `arr`
entries and the refusals of array proposals, so that the representation primitives' binding is
visible whatever a later stage does. -/
def tableCensus (bytes : ByteArray) (eqs : Json) (roots : List String) : IO (Array String) := do
  let env ← match Ixon.V3.decodeAnonymousEnv bytes with
    | .ok e => pure e
    | .error m => return #[s!"table census: decode: {m}"]
  let k1 ← match Src.AutoHints.normalizeEquationsJson env eqs roots with
    | .ok (k1, _) => pure k1
    | .error m => return #[s!"table census: hints: {m}"]
  let inp ← match Recheck.ingress bytes k1 [] with
    | .ok i => pure i
    | .error e => return #[s!"table census: {e.render}"]
  let cfg := Recheck.Config.forInput { table := { arrays := true } } inp
  let (table, diags, _) := Src.Table.build cfg.table inp.program inp.hints.proposals
  let n := Names.build inp.env inp.program
  let entries := table.resolve.toList.filterMap fun (c, r) =>
    match r with
    | .arr b _ => some s!"{b.leanName} ({n.cid c})"
    | _ => none
  let refused := diags.toList.filterMap fun d =>
    let s := d.render
    if (s.splitOn "arr").length > 1 then some s else none
  return #[s!"table (arrays on): {entries.length} arr entries {entries}",
    s!"table: {refused.length} array diagnostics {refused}"]

/-- One run: the front half on `roots`, its Anf numbers and its shapes. -/
def probeRoots (label : String) (bytes : ByteArray) (eqs : Json) (roots : List String)
    (dump : Option FilePath) (arrays : Bool := false) : IO Bool := do
  IO.println s!"== {label}: {roots.length} roots{if arrays then " (arrays on)" else ""}"
  match ← front bytes eqs roots arrays with
  | .error why =>
    IO.println s!"  front half: REFUSED"
    for w in why do IO.println s!"    {w}"
    if arrays then
      for l in ← tableCensus bytes eqs roots do IO.println s!"  {l}"
    return false
  | .ok fr =>
    let p := fr.produced
    let n := Names.build fr.inp.env p.src
    IO.println s!"  front half: reaches Fir ({if fr.retry then "with" else "without"} the inline \
      retry): {p.fir.funList.length} functions, {p.fir.ctors.length} constructors, \
      {p.fir.exports.length} exports"
    IO.println s!"  Anf budgets per middle-end stage:"
    for s in renderStages p.stages do IO.println s
    IO.println s!"  shrink rule firings {p.fires.total}, walk work {p.fires.work}"
    for l in arrayCensus n p.src p.fir do IO.println s!"  {l}"
    let mut ok := true
    for rootParam in [Shape.nat, Shape.any] do
      let v ← shapes n p.fir p.src fr.inp.names rootParam
      for l in v.lines do IO.println l
      ok := ok && v.ok
    if let some file := dump then
      let cert := infer p.fir { indOf := indOfSrc p.src, rootParam := .nat }
      let text := String.join (p.fir.funList.map fun (f, fd) =>
        let fs := cert.fn f
        s!"-- {n.fn p.fir f}: {fs.params.map render} -> {render fs.ret}\n-- shapes \
          {fs.vars.toList.map fun (x, σ) => s!"v{x}:{render σ}"}\n{fd.render f}\n")
      IO.FS.writeFile file text
      IO.println s!"  wrote {file}"
    return ok

def probe (dir : FilePath) (perEntry : Bool) (dump : Option FilePath) (arrays : Bool := false) :
    IO UInt32 := do
  let bytes ← IO.FS.readBinFile (closureFile dir)
  let eqs ← IO.ofExcept (Json.parse (← IO.FS.readFile (equationsFile dir)))
  let mut ok ← probeRoots "the unit (every entry)" bytes eqs entries dump arrays
  if perEntry then
    for e in entries do
      let r ← probeRoots e bytes eqs [e] none arrays
      ok := ok && r
  IO.println s!"bignat-unit-probe: {if ok then "ok" else "FAILED"}"
  return if ok then 0 else 1

def usage : String :=
  "usage: bignat-unit-probe freeze IX DIR [--arrays] | probe DIR [--per-entry] [--dump FILE] [--arrays]"

def main (args : List String) : IO UInt32 := do
  match args with
  | ["freeze", ix, dir] => freeze ix dir
  | ["freeze", ix, dir, "--arrays"] => freeze ix dir true
  | "probe" :: dir :: rest =>
    let perEntry := rest.contains "--per-entry"
    let dump := match rest.dropWhile (· != "--dump") with
      | _ :: f :: _ => some (FilePath.mk f)
      | _ => none
    probe dir perEntry dump (rest.contains "--arrays")
  | _ => IO.eprintln usage; return 2

end IxCCTests.BigNat.UnitProbe

def main (args : List String) : IO UInt32 := IxCCTests.BigNat.UnitProbe.main args
