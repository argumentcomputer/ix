import IxCC.Src.Load
import Std.Data.HashSet

/-! # translate-dump

The translator's data tool (`docs/certification-design.md`, CD3). It runs the front end on a
named closure with its `ix/compile-equations/2` sidecar, as `ixcc-aiur`'s driver does up to the
checked source program, and writes:

* `--census DIR`: `consts.tsv` (one row per constant: how SrcEval treats it, its binder classes,
  the size and features of its runtime term), `edges.tsv` (runtime references between
  constants), `inst.tsv` (the pairs of a constant and a concrete level instance SrcEval reaches
  from the root);
* `--slice NAMES --out FILE`: the runtime closure of the named constants as a Lean module: one
  `IxCC.Src.Term` per runtime term, a structure `Facts` of the program facts the translator's
  theorems assume, and the table of names.

Nothing here is trusted: the theorems the translator produces are stated against `Facts`, which
is checked against the program a build makes. -/

open IxCC IxCC.Src

namespace IxCC.Translate.Dump

/-! ## The front end -/

/-- The proposals of a name-keyed sidecar (`IxCCAiur.Driver.parseHintsForEnv`'s reading). -/
def proposalsOf (equations : Lean.Json) (named : Std.HashMap String IxCC.Ixon.Address) :
    Except String (Array Proposal) := do
  let eqArr ← (equations.getObjVal? "equations") >>= Lean.Json.getArr?
  let mut proposals : Array Proposal := #[]
  for e in eqArr do
    let defNm ← e.getObjVal? "definition" >>= Lean.Json.getStr?
    let eqNm ← e.getObjVal? "equation" >>= Lean.Json.getStr?
    match named[defNm]?, named[eqNm]? with
    | some defAddr, some eqAddr =>
      proposals := proposals.push
        { kind := .eqn, subject := defAddr, theorem? := some eqAddr, name? := some defNm }
    | _, _ => pure ()
  let thmArr ← match equations.getObjVal? "theorems" with
    | .ok v => v.getArr?
    | .error _ => pure #[]
  for t in thmArr do
    let kStr ← t.getObjVal? "kind" >>= Lean.Json.getStr?
    let kind ← Hints.theoremKind kStr
    let subjNm ← t.getObjVal? "subject" >>= Lean.Json.getStr?
    let thmNm ← t.getObjVal? "theorem" >>= Lean.Json.getStr?
    match named[subjNm]?, named[thmNm]? with
    | some subjAddr, some thmAddr =>
      proposals := proposals.push
        { kind, subject := subjAddr, theorem? := some thmAddr, name? := some subjNm }
    | _, _ => pure ()
  return proposals

/-- The checked source program of a root: decode, the kernel's acceptance, ingress, the table,
the kernel annotator's relevance, the relevance check and `Lazify` (`Src.Recheck.annotation`). -/
def front (bytes : ByteArray) (equations : Lean.Json) (root : String) :
    Except String (Program × Std.HashMap String IxCC.Ixon.Address) := do
  let env ← IxCC.Ixon.V3.decodeAnonymousEnv bytes (128 * 1024 * 1024) 65536 (8 * 1024 * 1024)
  let named ← AutoHints.extractNamedMap env
  let proposals ← proposalsOf equations named
  let rootAddr ← match named[root]? with
    | some a => pure a
    | none => throw s!"root {root} is not in the name table"
  let hints : Hints := { roots := #[(rootAddr, some root)], proposals }
  let limits : Ix.Kernel.Admission.Limits :=
    { KernelFront.defaultLimits with
      maxRecords := max KernelFront.defaultLimits.maxRecords 65536
      maxBlobs := max KernelFront.defaultLimits.maxBlobs 65536
      maxRecordBytes := max KernelFront.defaultLimits.maxRecordBytes (8 * 1024 * 1024)
      maxTotalBytes := max KernelFront.defaultLimits.maxTotalBytes (128 * 1024 * 1024) }
  let acc ← (KernelFront.accept env limits).mapError fun r => s!"kernel: {r.report}"
  let () ← (KernelFront.defaultModeCheck acc).mapError fun r => s!"mode-check: {r.report}"
  let pins := KernelFront.pinsOfTable acc.table
  let records ← (Ingress.reach env (Ingress.Seeds.of hints pins) (8 * 1024 * 1024) 65536).mapError
    fun m => s!"reach: {m}"
  let p ← (Ingress.readConsts env records (hints.roots.map (·.1))).mapError fun m =>
    s!"ingress: {m}"
  let p := { p with known := { pins } }
  let p := { p with known := Pinned.known p }
  let rd ← (KernelFront.Reading.build acc p).mapError fun m => s!"faithful: {m}"
  let kernel : KernelFront.Kernel := { acc, rd, fe := Ix.Kernel.mkFEnv acc.env }
  let (table, _, _) := Table.build {} p hints.proposals
  let p := { p with table }
  let ann ← (kernel.annotateChecked p).mapError fun m => s!"annotate: {m}"
  match IxCC.Src.Recheck.annotation p ann with
  | .ok (p, _) => pure (p, named)
  | .error (.install m) => throw s!"relevance install: {m}"
  | .error (.table m) => throw s!"table: {m}"
  | .error (.relevance errs) => throw s!"relevance: {errs.size} errors"

/-! ## How SrcEval treats a constant -/

/-- The rule of `evalConst` a constant takes. -/
def evalClass (p : Program) (c : CId) : String :=
  match p.table.resolveOf c with
  | some (.prim _) => "prim"
  | some (.word ..) => "word"
  | some (.array ..) => "array"
  | some (.limb ..) => "limb"
  | some (.csimp ..) => "csimp"
  | some (.eqn ..) => "eqn"
  | some (.case _) => "case"
  | none =>
    match p.decl? c with
    | some (.ctor ..) => "ctor"
    | some (.recr ..) => "recr"
    | some (.quot .ctor ..) => "quotMk"
    | some (.quot .lift ..) => "quotLift"
    | some (.defn .defn .safe ..) => "def"
    | some (.defn .opaq .safe ..) => if p.table.isOpaqueByValue c then "opaqueByValue" else "stuck-opaque"
    | some (.thm ..) | some (.defn .thm ..) => "stuck-theorem"
    | some (.defn ..) => "stuck-unsafe"
    | some (.induct ..) => "stuck-inductive"
    | some (.quot ..) => "stuck-quot"
    | some (.axio ..) => "stuck-axiom"
    | none => "stuck-missing"

/-- The terms SrcEval runs for a constant. -/
def runtimeTerms (p : Program) (c : CId) : List Term :=
  match p.table.resolveOf c with
  | some (.eqn _ body) => [body]
  | some (.csimp g us _) => [.const g us]
  | some _ => []
  | none =>
    match p.decl? c with
    | some (.defn .defn .safe _ _ v) => [v]
    | some (.defn .opaq .safe _ _ v) => if p.table.isOpaqueByValue c then [v] else []
    | some (.recr _ _ _ _ _ _ _ _ rules _) => rules.map (·.rhs)
    | _ => []

/-- Features of a runtime term. -/
structure Feat where
  nodes : Nat := 0
  lams : Nat := 0
  lets : Nat := 0
  projs : Nat := 0
  strs : Nat := 0
  lits : Nat := 0
  byName : Nat := 0
  condRel : Nat := 0
  capped : Nat := 0
  deriving Inhabited

def relIsCond (r : Rel) : Bool :=
  match r.irrWhen with
  | .allZero (_ :: _) => true
  | _ => false

/-- The node budget of one walk: a term is a DAG whose tree expansion can be exponential. -/
def walkBudget : Nat := 300000

/-- What one walk collects. -/
structure Acc where
  budget : Nat := walkBudget
  refs : Array CId := #[]
  inst : Array (CId × Levels) := #[]
  feat : Feat := {}
  projIds : Array CId := #[]

/-- One budgeted walk. With `ls?`, the positions SrcEval evaluates at that instance; without,
the positions that are not irrelevant at every instance; with `all`, every position. -/
def walk (ls? : Option Levels) (all : Bool) : Term → Acc → Acc
  | t, acc =>
    if acc.budget == 0 then { acc with feat := { acc.feat with capped := 1 } } else
    let acc := { acc with budget := acc.budget - 1
                          feat := { acc.feat with nodes := acc.feat.nodes + 1 } }
    let skip (r : Rel) : Bool :=
      !all && (match ls? with | some ls => r.irrAt ls | none => r.alwaysIrr)
    match t with
    | .const c us =>
      { acc with refs := acc.refs.push c
                 inst := match ls? with
                   | some ls => acc.inst.push (c, us.map (evalUniv ls))
                   | none => acc.inst }
    | .app f a m r =>
      let acc := { acc with feat := { acc.feat with
        byName := acc.feat.byName + (if m == .byName then 1 else 0)
        condRel := acc.feat.condRel + (if relIsCond r then 1 else 0) } }
      let acc := walk ls? all f acc
      if skip r then acc else walk ls? all a acc
    | .lam _ d b =>
      let acc := { acc with feat := { acc.feat with lams := acc.feat.lams + 1 } }
      let acc := if all then walk ls? all d acc else acc
      walk ls? all b acc
    | .pi _ d b => if all then walk ls? all b (walk ls? all d acc) else acc
    | .letE _ _ r ty v b =>
      let acc := { acc with feat := { acc.feat with lets := acc.feat.lets + 1 } }
      let acc := if all then walk ls? all ty acc else acc
      let acc := if skip r then acc else walk ls? all v acc
      walk ls? all b acc
    | .proj s _ e =>
      walk ls? all e { acc with feat := { acc.feat with projs := acc.feat.projs + 1 }
                                projIds := acc.projIds.push s }
    | .strLit _ => { acc with feat := { acc.feat with strs := acc.feat.strs + 1 } }
    | .natLit _ => { acc with feat := { acc.feat with lits := acc.feat.lits + 1 } }
    | _ => acc

/-- Constants in positions SrcEval may evaluate at some instance. -/
def refsOf (t : Term) (acc : Array CId) : Array CId := acc ++ (walk none false t {}).refs

/-- Every constant a term names, in any position (within the budget). -/
def allRefsOf (t : Term) (acc : Array CId) : Array CId := acc ++ (walk none true t {}).refs

/-- Constants with their concrete level instances, in positions SrcEval evaluates at `ls`. -/
def instRefs (ls : Levels) (t : Term) (acc : Array (CId × Levels)) : Array (CId × Levels) :=
  acc ++ (walk (some ls) false t {}).inst

def featOf (t : Term) (ft : Feat) : Feat :=
  let f := (walk none false t {}).feat
  { nodes := ft.nodes + f.nodes, lams := ft.lams + f.lams, lets := ft.lets + f.lets
    projs := ft.projs + f.projs, strs := ft.strs + f.strs, lits := ft.lits + f.lits
    byName := ft.byName + f.byName, condRel := ft.condRel + f.condRel, capped := ft.capped + f.capped }

def dedup (xs : Array CId) : Array CId := Id.run do
  let mut seen : Std.HashSet CId := {}
  let mut out : Array CId := #[]
  for x in xs do
    if !seen.contains x then
      seen := seen.insert x
      out := out.push x
  return out

/-- Whether an inductive has one constructor with a relevant field of function type. -/
def dictLike (p : Program) (t : CId) : Bool :=
  match p.decl? t with
  | some (.induct _ _ np _ _ [k]) =>
    match p.decl? k with
    | some (.ctor _ _ _ _ _ _ ty) =>
      ((ty.pis.1.drop np).any fun (b, d) => b.rel.irrWhen == .never &&
        (match d with | .pi .. => true | _ => false))
    | _ => false
  | _ => false

/-- Binder classes of a runtime term's leading λs (the relevance annotation is on those, not on
the declared type): types, proofs, level-conditional, relevant; and among the relevant ones,
those of function type and those of a dictionary-like structure type. -/
structure Binders where
  types : Nat := 0
  proofs : Nat := 0
  cond : Nat := 0
  rel : Nat := 0
  fn : Nat := 0
  dict : Nat := 0

def bindersOf (p : Program) (ty : Term) : Binders :=
  ty.lams.1.foldl (init := {}) fun acc (b, d) =>
    match b.rel.irrWhen with
    | .never =>
      let isFn := match d with | .pi .. => true | _ => false
      let isDict := match d.spine.1 with
        | .const t _ => dictLike p t
        | _ => false
      { acc with rel := acc.rel + 1, fn := acc.fn + (if isFn then 1 else 0)
                 dict := acc.dict + (if isDict then 1 else 0) }
    | .allZero [] => if b.rel == .type then { acc with types := acc.types + 1 }
                     else { acc with proofs := acc.proofs + 1 }
    | .allZero _ => { acc with cond := acc.cond + 1 }

/-! ## Walks -/

/-- The level instances SrcEval reaches from the root at `[]`. -/
def walkInst (p : Program) (root : CId) : Array (CId × Levels) := Id.run do
  let mut seen : Std.HashSet (CId × Levels) := {}
  let mut queue : Array (CId × Levels) := #[(root, [])]
  seen := seen.insert (root, [])
  let mut i := 0
  while i < queue.size && queue.size < 2000000 do
    let (c, ls) := queue[i]!
    i := i + 1
    for t in runtimeTerms p c do
      for r in instRefs ls t #[] do
        if !seen.contains r then
          seen := seen.insert r
          queue := queue.push r
  return queue

/-- The constants reachable through runtime references. -/
def walkRefs (p : Program) (roots : List CId) : Array CId := Id.run do
  let mut seen : Std.HashSet CId := {}
  let mut queue : Array CId := #[]
  for r in roots do
    if !seen.contains r then
      seen := seen.insert r
      queue := queue.push r
  let mut i := 0
  while i < queue.size do
    let c := queue[i]!
    i := i + 1
    for t in runtimeTerms p c do
      for d in refsOf t #[] do
        if !seen.contains d then
          seen := seen.insert d
          queue := queue.push d
  return queue

/-! ## Output -/

def nameOf (names : Std.HashMap IxCC.Ixon.Address (List String)) (p : Program) (c : CId) : String :=
  match names[p.addr c]? with
  | some (n :: ns) =>
    -- a name the export realised outside any module (a matcher splitter's helper,
    -- `_private.0.…`) is in no library: prefer another name of the same constant
    match (n :: ns).find? (fun m => !m.startsWith "_private.0.") with
    | some m => m
    | none => n
  | _ => s!"?{c}"

/-- How the stored value of a definition recurses, by the names it mentions. -/
def recStyle (names : Std.HashMap IxCC.Ixon.Address (List String)) (p : Program) (c : CId) :
    String :=
  match p.decl? c with
  | some (.defn _ _ _ _ v) =>
    let ns := (dedup (allRefsOf v #[])).toList.map (nameOf names p)
    if ns.any (fun n => (n.splitOn "WellFounded").length > 1 || (n.splitOn "._unary").length > 1
        || (n.splitOn "._mutual").length > 1) then "wf"
    else if ns.any (fun n => n.endsWith ".brecOn" || n.endsWith ".rec" || n.endsWith ".below"
        || n.endsWith ".binductionOn") then "structural"
    else "-"
  | _ => "-"

def censusRow (names : Std.HashMap IxCC.Ixon.Address (List String)) (p : Program) (c : CId)
    (reached : Bool) (ninst : Nat) : String :=
  let nnames := (names[p.addr c]?.getD []).length
  let kind := match p.decl? c with | some d => d.kindName | none => "missing"
  let lvls := match p.decl? c with | some d => d.lvls | none => 0
  let terms := runtimeTerms p c
  let b := match terms with | t :: _ => bindersOf p t | [] => {}
  let ft := terms.foldl (fun ft t => featOf t ft) ({} : Feat)
  let self := terms.any fun t => (refsOf t #[]).contains c
  let lazy := match p.table.lazyOf c with | some a => toString a | none => "-"
  let recKind := match p.table.recKindOf c with
    | some .ordinary => "ordinary" | some (.subsingleton ..) => "subsingleton"
    | some .empty => "empty" | none => "-"
  String.intercalate "\t"
    [toString c, nameOf names p c, toString nnames, kind, evalClass p c, toString lvls,
     (if reached then "1" else "0"), toString ninst, lazy, recKind,
     toString b.types, toString b.proofs, toString b.cond, toString b.rel, toString b.fn,
     toString b.dict, toString ft.nodes, toString ft.lams, toString ft.lets, toString ft.projs,
     toString ft.strs, toString ft.lits, toString ft.byName, toString ft.condRel, toString ft.capped,
     (if self then "1" else "0"), (if reached then recStyle names p c else "-")]

def censusHeader : String :=
  String.intercalate "\t"
    ["cid", "name", "nnames", "kind", "class", "lvls", "reached", "ninst", "lazy", "reckind",
     "b_type", "b_proof", "b_cond", "b_rel", "b_fn", "b_dict", "nodes", "lams", "lets", "projs",
     "strs", "lits", "byname", "condrel", "over", "selfrec", "recstyle"]

def writeCensus (dir : String) (names : Std.HashMap IxCC.Ixon.Address (List String))
    (p : Program) (root : CId) : IO Unit := do
  let reach := walkRefs p [root]
  IO.eprintln s!"census: {reach.size} reached"
  let reachSet : Std.HashSet CId := reach.foldl (fun s c => s.insert c) {}
  let insts := walkInst p root
  IO.eprintln s!"census: {insts.size} level instances"
  let mut ninst : Std.HashMap CId Nat := {}
  for (c, _) in insts do
    ninst := ninst.insert c (ninst.getD c 0 + 1)
  let mut rows : Array String := #[censusHeader]
  for c in [0:p.size] do
    rows := rows.push (censusRow names p c (reachSet.contains c) (ninst.getD c 0))
  IO.FS.writeFile s!"{dir}/consts.tsv" (String.intercalate "\n" rows.toList ++ "\n")
  let mut edges : Array String := #[]
  for c in reach do
    let ds := (dedup ((runtimeTerms p c).foldl (fun acc t => refsOf t acc) #[])).toList
    for d in ds do
      edges := edges.push s!"{c}\t{d}"
    match p.table.resolveOf c with
    | some (.case r) => edges := edges.push s!"{c}\t{r}\tcase"
    | _ => pure ()
  IO.FS.writeFile s!"{dir}/edges.tsv" (String.intercalate "\n" edges.toList ++ "\n")
  let instRows := insts.toList.map fun (c, ls) =>
    s!"{c}\t{nameOf names p c}\t{String.intercalate "," (ls.map toString)}"
  IO.FS.writeFile s!"{dir}/inst.tsv" (String.intercalate "\n" instRows ++ "\n")
  IO.println s!"census: {p.size} constants, {reach.size} reached, {insts.size} level instances"

def termText (t : Term) : String := (repr t).pretty 100

def primText (op : PrimOp) : String := "IxCC.Src.PrimOp." ++ op.name

/-- The largest tree a term may have to be printed as Lean data. -/
def termCap : Nat := 400000

/-- The rows as a balanced search tree, in Lean syntax. -/
def treeText (rows : Array (Nat × String)) : Nat → Nat → Nat → String
  | 0, _, _ => ".leaf"
  | fuel + 1, lo, hi =>
    if lo ≥ hi then ".leaf"
    else
      let mid := (lo + hi) / 2
      let (k, r) := rows[mid]!
      s!"(.node\n{treeText rows fuel lo mid}\n{k} ({r})\n{treeText rows fuel (mid + 1) hi})"

/-- Whether the variable `k` occurs in a position that is not irrelevant at every instance. -/
def occursVar : Nat → Term → Bool
  | k, .var i => i == k
  | k, .app f a _ r => occursVar k f || (!r.alwaysIrr && occursVar k a)
  | k, .lam _ _ b => occursVar (k + 1) b
  | k, .letE _ _ r _ v b => (!r.alwaysIrr && occursVar k v) || occursVar (k + 1) b
  | k, .proj _ _ e => occursVar k e
  | _, _ => false

/-- Whether a constant's body uses its `i`th argument: `1`, `0`, or `-` if not known. -/
def paramUsed (p : Program) (c : CId) (i : Nat) : String :=
  match runtimeTerms p c with
  | [t] =>
    let (bs, body) := t.lams
    if i < bs.length then (if occursVar (bs.length - 1 - i) body then "1" else "0") else "-"
  | _ => "-"

/-- String literals with the application they are an argument of: head, argument index, whether
the head's body uses that argument, and the text. -/
def strSites (names : Std.HashMap IxCC.Ixon.Address (List String)) (p : Program) :
    Nat → Term → Array String → Array String
  | 0, _, acc => acc
  | fuel + 1, t, acc =>
    match t with
    | .app .. =>
      let (h, as) := t.spine
      let headName := match h with
        | .const c _ => nameOf names p c
        | .var _ => "<var>"
        | _ => "<term>"
      let acc := strSites names p fuel h acc
      (as.zipIdx.foldl (init := acc) fun acc ((a, _, r), i) =>
        if r.alwaysIrr then acc
        else match a with
          | .strLit s =>
            let used := match h with
              | .const c _ => paramUsed p c i
              | _ => "-"
            acc.push s!"{headName}\t{i}\t{used}\t{repr s}"
          | _ => strSites names p fuel a acc)
    | .lam _ _ b => strSites names p fuel b acc
    | .letE _ _ r _ v b =>
      let acc := if r.alwaysIrr then acc else
        match v with
        | .strLit s => acc.push s!"<let>\t0\t-\t{repr s}"
        | _ => strSites names p fuel v acc
      strSites names p fuel b acc
    | .proj _ _ e => strSites names p fuel e acc
    | .strLit s => acc.push s!"<result>\t0\t-\t{repr s}"
    | _ => acc

def writeStrs (file : String) (names : Std.HashMap IxCC.Ixon.Address (List String))
    (p : Program) (root : CId) : IO Unit := do
  let mut out : Array String := #["function\thead\targ\tused\ttext"]
  for c in walkRefs p [root] do
    for t in runtimeTerms p c do
      for l in strSites names p 200000 t #[] do
        out := out.push s!"{nameOf names p c}\t{l}"
  IO.FS.writeFile file (String.intercalate "\n" out.toList ++ "\n")

/-- Functions bottom-up: a callee before its callers where the reference graph allows. -/
def bottomUp (p : Program) (roots : List CId) : Array CId := Id.run do
  let mut seen : Std.HashSet CId := {}
  let mut out : Array CId := #[]
  let mut stack : Array (CId × List CId) := #[]
  for r in roots do
    if seen.contains r then continue
    seen := seen.insert r
    stack := stack.push (r, (dedup ((runtimeTerms p r).foldl (fun acc t => refsOf t acc) #[])).toList)
    while !stack.isEmpty do
      let (c, rest) := stack.back!
      match rest with
      | [] =>
        stack := stack.pop
        out := out.push c
      | d :: ds =>
        stack := stack.pop.push (c, ds)
        if !seen.contains d then
          seen := seen.insert d
          stack := stack.push
            (d, (dedup ((runtimeTerms p d).foldl (fun acc t => refsOf t acc) #[])).toList)
  return out

def writeOrder (file : String) (names : Std.HashMap IxCC.Ixon.Address (List String))
    (p : Program) (root : CId) (roots : List CId) : IO Unit := do
  let mut lvl : Std.HashMap CId Levels := {}
  for (c, ls) in walkInst p root do
    lvl := lvl.insert c ls
  let mut out : Array String := #[]
  for c in bottomUp p roots do
    let cls := evalClass p c
    if cls == "def" || cls == "eqn" then
      out := out.push s!"{nameOf names p c}\t{String.intercalate " " ((lvl.getD c []).map toString)}"
  IO.FS.writeFile file (String.intercalate "\n" out.toList ++ "\n")

/-- The slice as Lean modules: the terms (in `parts` files when asked), and the main module
with the rows, the manifest and the name table. -/
def sliceTexts (ns modPrefix : String) (parts : Nat)
    (names : Std.HashMap IxCC.Ixon.Address (List String)) (p : Program) (roots : List CId) :
    Array String × String := Id.run do
  let cs := (walkRefs p roots).qsort (· < ·)
  let mut defs : Array String := #[]
  let mut rows : Std.HashMap Nat String := {}
  let mut notes : Array String := #[]
  let mut needInd : Std.HashSet CId := {}
  let mut projIds : Std.HashSet CId := {}
  let ctorRow (c : CId) : Option String :=
    match p.decl? c with
    | some (.ctor _ _ ind cidx np nf _) =>
      if some c == p.known.natZero then some s!"IxCC.Translate.Row.natZero {c}"
      else if some c == p.known.natSucc then some s!"IxCC.Translate.Row.natSucc {c}"
      else some s!"IxCC.Translate.Row.ctor {c} {ind} {cidx} {np} {nf}"
    | _ => none
  for c in cs do
    let nm := nameOf names p c
    notes := notes.push s!"-- {c}\t{evalClass p c}\t{nm}"
    for t in runtimeTerms p c do
      for s in (walk none false t {}).projIds do
        projIds := projIds.insert s
    match p.table.resolveOf c with
    | some (.eqn _ body) =>
      if body.nodesLe termCap then
        defs := defs.push s!"/-- `{nm}` (equation body). -/\ndef B_{c} : IxCC.Src.Term :=\n  {termText body}\n"
        rows := rows.insert c s!"IxCC.Translate.Row.eqn {c} B_{c}"
      else notes := notes.push s!"-- TOOBIG {c}"
    | some (.prim op) => rows := rows.insert c s!"IxCC.Translate.Row.prim {c} {primText op}"
    | some (.word w op _) =>
      match p.wordCtor? w, p.known.bitVecOfFin, p.known.finMk, p.wordCtor? (op.resultWidth w) with
      | some cU, some cBV, some cFin, some cU' =>
        rows := rows.insert c s!"IxCC.Translate.Row.word {c} ({(repr w).pretty 100}) ({(repr op).pretty 100}) {cU} {cBV} {cFin} {cU'}"
        for k in [cU, cBV, cFin, cU'] do
          match p.decl? k with
          | some (.ctor _ _ ind _ _ _ _) => needInd := needInd.insert ind
          | _ => pure ()
      | _, _, _, _ => notes := notes.push s!"-- UNSUPPORTED {c} word operation without pinned constructors"
    | some (.case r) =>
      match p.decl? r, p.table.recKindOf r with
      | some (.recr _ _ _ np _ nmin ni ind _ _), some .ordinary =>
        rows := rows.insert c s!"IxCC.Translate.Row.cases {c} {r} {ind} {np} {nmin} {ni}"
        needInd := needInd.insert ind
      | _, _ => notes := notes.push s!"-- UNSUPPORTED {c} case with a non-ordinary recursor"
    | some _ => notes := notes.push s!"-- UNSUPPORTED {c} {evalClass p c}"
    | none =>
      match p.decl? c with
      | some (.defn .defn .safe _ _ v) =>
        if v.nodesLe termCap then
          defs := defs.push s!"/-- `{nm}` (definition value). -/\ndef B_{c} : IxCC.Src.Term :=\n  {termText v}\n"
          rows := rows.insert c s!"IxCC.Translate.Row.defn {c} B_{c}"
        else notes := notes.push s!"-- TOOBIG {c}"
      | some (.ctor ..) =>
        match ctorRow c with
        | some r => rows := rows.insert c r
        | none => pure ()
      | some (.recr _ _ _ np nmot nmin ni ind rules _) =>
        match p.table.recKindOf c with
        | some .ordinary =>
          if rules.all (fun ru => ru.rhs.nodesLe termCap) then
            defs := defs.push s!"/-- `{nm}` (recursor rules). -/\ndef R_{c} : List IxCC.Src.Rule := [\n{String.intercalate ",\n" (rules.map fun ru => s!"  IxCC.Src.Rule.mk {ru.ctor} {ru.fields} (\n  {termText ru.rhs})")}]\n"
            rows := rows.insert c s!"IxCC.Translate.Row.recr {c} {ind} {np} {nmot} {nmin} {ni} R_{c}"
            needInd := needInd.insert ind
          else notes := notes.push s!"-- TOOBIG {c}"
        | some (.subsingleton w srcs) =>
          if rules.all (fun ru => ru.rhs.nodesLe termCap) then
            defs := defs.push s!"/-- `{nm}` (recursor rules). -/\ndef R_{c} : List IxCC.Src.Rule := [\n{String.intercalate ",\n" (rules.map fun ru => s!"  IxCC.Src.Rule.mk {ru.ctor} {ru.fields} (\n  {termText ru.rhs})")}]\n"
            rows := rows.insert c s!"IxCC.Translate.Row.recrSub {c} {ind} {np} {nmot} {nmin} {ni} R_{c} ({(repr w).pretty 100}) {(repr srcs).pretty 100}"
          else notes := notes.push s!"-- TOOBIG {c}"
        | _ => notes := notes.push s!"-- UNSUPPORTED {c} recursor of a non-ordinary kind"
      | some (.quot .ctor ..) => rows := rows.insert c s!"IxCC.Translate.Row.quotMk {c}"
      | _ => notes := notes.push s!"-- UNSUPPORTED {c} {evalClass p c}"
  -- structures projected from, and every constructor of a matched or projected type
  for s in projIds.toList do
    match p.decl? s with
    | some (.induct _ _ _ _ _ [k]) =>
      rows := rows.insert s s!"IxCC.Translate.Row.struct {s} {k}"
      needInd := needInd.insert s
    | _ => notes := notes.push s!"-- UNSUPPORTED {s} projection from a type that is not a structure"
  for ind in needInd.toList do
    match p.decl? ind with
    | some (.induct _ _ _ _ _ ctors) =>
      for k in ctors do
        if !rows.contains k then
          match ctorRow k with
          | some r => rows := rows.insert k r
          | none => pure ()
    | _ => pure ()
  -- names: every constant with a row, and every constructor of the program
  let mut table : Array String := #[]
  for c in [0:p.size] do
    let isCtor := match p.decl? c with | some (.ctor ..) => true | _ => false
    if rows.contains c || isCtor then
      for n in names[p.addr c]?.getD [] do
        table := table.push s!"  ({repr n}, {c})"
  let rowArr := rows.toArray.qsort (fun a b => a.1 < b.1)
  -- the terms, in parts
  let nparts := if parts == 0 then 1 else parts
  let mut chunks : Array (Array String) := Array.replicate nparts #[]
  let mut sizes : Array Nat := Array.replicate nparts 0
  for d in defs do
    let mut best := 0
    for i in [0:nparts] do
      if sizes[i]! < sizes[best]! then best := i
    chunks := chunks.modify best (·.push d)
    sizes := sizes.modify best (· + d.length)
  let header := ["/-! Generated by `translate-dump`; do not edit. -/", "",
    "set_option maxRecDepth 100000", "set_option maxHeartbeats 0", ""]
  let partTexts : Array String :=
    if parts == 0 then #[]
    else chunks.map fun ch => String.intercalate "\n"
      (["import IxCCTranslate.Core", ""] ++ header ++ [s!"namespace {ns}", ""] ++ ch.toList ++
        [s!"end {ns}", ""])
  let imports :=
    if parts == 0 then ["import IxCCTranslate.Core"]
    else (List.range nparts).map fun i => s!"import {modPrefix}{i + 1}"
  let boolT := p.known.boolTrue.getD 0
  let boolF := p.known.boolFalse.getD 0
  let nat := p.known.nat.getD 0
  let root := match p.roots[0]? with | some (_, c) => c | none => 0
  let main := String.intercalate "\n"
    (imports ++ [""] ++ header ++ [s!"namespace {ns}", ""] ++ notes.toList ++ [""] ++
     (if parts == 0 then defs.toList else []) ++
     ["/-- The rows of the program the theorems are proved against. -/",
      "def rows : IxCC.Translate.RowTree :=",
      treeText rowArr 64 0 rowArr.size, "",
      "/-- The manifest: the rows, the pinned `Bool` and `Nat`, the root. -/",
      "def manifest : IxCC.Translate.Manifest :=",
      s!"  \{ rows := rows, boolT := {boolT}, boolF := {boolF}, nat := {nat}, root := {root} }", "",
      "/-- The program facts the theorems assume. -/",
      "abbrev Facts (P : IxCC.Src.Program) : Prop := IxCC.Translate.Facts manifest P", "",
      "/-- Lean names and their constant numbers. -/",
      "def cidTable : List (String × Nat) := [",
      String.intercalate ",\n" table.toList, "]", "", s!"end {ns}", ""])
  return (partTexts, main)

structure Opts where
  ixe : String := ""
  eq : String := ""
  root : String := ""
  census : Option String := none
  slice : List String := []
  all : Bool := false
  out : Option String := none
  ns : String := "IxccSlice"
  parts : Nat := 0
  modPrefix : String := ""
  order : Option String := none
  strs : Option String := none

def parseArgs : List String → Opts → Except String Opts
  | [], o => .ok o
  | "--ixe" :: v :: rest, o => parseArgs rest { o with ixe := v }
  | "--equations" :: v :: rest, o => parseArgs rest { o with eq := v }
  | "--root" :: v :: rest, o => parseArgs rest { o with root := v }
  | "--census" :: v :: rest, o => parseArgs rest { o with census := some v }
  | "--slice" :: v :: rest, o => parseArgs rest { o with slice := o.slice ++ v.splitOn "," }
  | "--all" :: rest, o => parseArgs rest { o with all := true }
  | "--out" :: v :: rest, o => parseArgs rest { o with out := some v }
  | "--ns" :: v :: rest, o => parseArgs rest { o with ns := v }
  | "--parts" :: v :: rest, o => parseArgs rest { o with parts := v.toNat! }
  | "--module" :: v :: rest, o => parseArgs rest { o with modPrefix := v }
  | "--order" :: v :: rest, o => parseArgs rest { o with order := some v }
  | "--strs" :: v :: rest, o => parseArgs rest { o with strs := some v }
  | a :: _, _ => .error s!"unknown argument {a}"

/-- The outputs, for a source program and its name table. -/
def runOn (o : Opts) (p : Program) (named : Std.HashMap String IxCC.Ixon.Address) : IO UInt32 := do
  let names : Std.HashMap IxCC.Ixon.Address (List String) :=
    named.fold (init := {}) fun m nm a => m.insert a (nm :: m.getD a [])
  let root ← match p.roots[0]? with
    | some (_, c) => pure c
    | none => throw (IO.userError "no root")
  IO.eprintln s!"front: {p.size} constants, root {root}"
  match o.census with
  | some dir => writeCensus dir names p root
  | none => pure ()
  match o.strs with
  | some file => writeStrs file names p root
  | none => pure ()
  let mut roots : List CId := []
  if o.all then roots := [root]
  for n in o.slice do
    match named[n]? with
    | some a =>
      match p.lookup a with
      | some c => roots := roots ++ [c]
      | none => IO.eprintln s!"slice: {n} is not in the program"
    | none => IO.eprintln s!"slice: {n} is not in the name table"
  match o.order with
  | some file => writeOrder file names p root roots
  | none => pure ()
  match o.out with
  | some file =>
    let (partTexts, main) := sliceTexts o.ns o.modPrefix o.parts names p roots
    IO.FS.writeFile file main
    let stem := (file.dropEnd 5).toString
    for i in [0:partTexts.size] do
      IO.FS.writeFile s!"{stem}{i + 1}.lean" partTexts[i]!
    IO.println s!"slice: {roots.length} roots written to {file} ({partTexts.size} parts)"
  | none => pure ()
  return 0

def run (args : List String) : IO UInt32 := do
  let o ← IO.ofExcept (parseArgs args {})
  let bytes ← IO.FS.readBinFile o.ixe
  let text ← IO.FS.readFile o.eq
  let json ← IO.ofExcept (Lean.Json.parse text)
  IO.eprintln "front: start"
  let (p, named) ← IO.ofExcept (front bytes json o.root)
  runOn o p named

end IxCC.Translate.Dump
