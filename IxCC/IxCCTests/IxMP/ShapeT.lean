import IxCCCorrect.GroundShapeT
import IxCC.Shape.Src.ProduceT
import IxCC.Compile
import IxCC.Src.AutoHints

/-! # `ixmp-shape`: the Tier2 shape decision with arrays on a compiled program (lane S2, E4)

Compiles a closure on the certified plain-RC route as `ixmp-ground` does (ingress with the
`ix compile` sidecar, `Compile.certify .on` under `withRetry`; no executable is built), takes the
checked source the replay made, and reports:

* the old decision (`SrcShape.certOk` on `shapeCertOf`, and `shapeRootB` at root 0), for reference;
* the decision with arrays (`SrcShape.certOkT` on `Produce.produceAllT`'s certificate, and
  `shapeRootB` unchanged): **accepted** when both are true, which by `neverStuck_of_checkT` and
  `returnsCanon_of_shapeT` gives `NeverStuck` and canonical results on every input of the root's
  arity (traps allowed). Otherwise the instances the pruning dropped, with their kind and shape;
* **negative controls**, each of which must be refused: (N1) every array primitive of the program
  at an instance whose array operand is a `Nat` (F6a would be stuck), and at levels `[1]` (F6a is
  stuck off universe 0); (N2) `divWideQ`/`divWideR` at their word shape (F6w is stuck when the high
  word is not below the divisor); (N3) the program with its `Array.size` entry rebound to
  `Array.extract` (which F6a does not compute): SrcEval is run on both programs at the given input,
  the original must not be stuck and the mutant must be, and the decision must refuse the mutant's
  root.

This is a test program. Exit `0`: accepted and every control refused; `1`: the root's shape is
refused; `2`: not compiled; `3`: a negative control was accepted, or the run on the input does not
behave as stated. -/

namespace IxCCTests.IxMP.ShapeT

open IxCC IxCC.Correct
open IxCC.Shape (Shape arrows)

/-- A constant's name from the closure's metadata, else its address. -/
def nameOf (names : Std.HashMap String Ixon.Address) (p : Src.Program) (c : Src.CId) : String :=
  let a := p.addr c
  match names.toList.find? (fun (_, b) => b == a) with
  | some (n, _) => n
  | none => s!"#{((toString a).take 10).toString}"

/-- The kind of a table resolution. -/
def kindOf : Option Src.Resolve → String
  | some (.prim op) => s!"prim {op.name}"
  | some (.csimp ..) => "csimp"
  | some (.eqn ..) => "eqn"
  | some (.case _) => "case"
  | some (.word w op _) => s!"word {op.leanName w}"
  | some (.array op _) => s!"array {repr op}"
  | some (.limb op _) => s!"limb {op.leanName}"
  | none => "body"

def renderResult : Sem.Result Src.Value → String
  | .ok v => s!"ok ({v.shape})"
  | .timeout => "timeout"
  | .trap => "trap"
  | .stuck => "stuck"
  | .resource _ => "resource"

def resName : Option IxCC.Grounding.FoTy → String
  | some .nat => "Nat"
  | some (.enum _) => "an enumeration"
  | none => "none"

def short (s : String) (n : Nat := 160) : String :=
  if s.length ≤ n then s else (s.take n).toString ++ "…"

/-- A shape, compactly: `N` a natural, `wB` a word of `B` bits, `[e]` an array, `dI` data entry `I`,
`E` an enumeration, `_` irrelevant. -/
def showShape : Shape → String
  | .nat => "N"
  | .enum _ => "E"
  | .data d => s!"d{d}"
  | .irr => "_"
  | .fn a b => s!"({showShape a} → {showShape b})"
  | .inter a b => s!"({showShape a} ∧ {showShape b})"
  | .any => "any"
  | .natLt b => s!"N<{b}"
  | .arr e _ => s!"[{showShape e}]"
  | .word w => s!"w{w.bits}"

/-- The constants a term names at levels `ls`, instantiated, that have no instance in `insts`. -/
def missingIn (insts : List (Src.CId × Src.Levels × Shape)) (ls : Src.Levels) :
    Src.Term → List (Src.CId × Src.Levels) → List (Src.CId × Src.Levels)
  | .const c us, acc =>
    let ls' := us.map (Src.evalUniv ls)
    if (SrcShape.instsOf insts c ls').isEmpty && !acc.contains (c, ls') then acc ++ [(c, ls')]
    else acc
  | .app f a _ r, acc =>
    if r.irrAt ls then missingIn insts ls f acc
    else missingIn insts ls a (missingIn insts ls f acc)
  | .lam _ _ t, acc => missingIn insts ls t acc
  | .letE _ _ r _ v b, acc =>
    if r.irrAt ls then missingIn insts ls b acc
    else missingIn insts ls b (missingIn insts ls v acc)
  | .proj _ _ e, acc => missingIn insts ls e acc
  | _, acc => acc

/-- A term's head, briefly. -/
def headName (src : Src.Program) (names : Std.HashMap String Ixon.Address) : Src.Term → String
  | .const c _ => nameOf names src c
  | .var i => s!"#{i}"
  | .lam .. => "λ"
  | .letE .. => "let"
  | .proj _ i _ => s!"proj {i}"
  | .natLit n => s!"{n}"
  | .app .. => "app"
  | _ => "term"

/-- **Where the check of `t` against `σ` fails**, retracing `chkWith`/`synth` (a reading, unproved;
by fuel): the first relevant subterm whose synthesis does not give what its position needs. -/
def explain (src : Src.Program) (names : Std.HashMap String Ixon.Address) (cert : SrcShape.Cert)
    (ls : Src.Levels) : Nat → List Shape → Src.Term → Shape → String
  | 0, _, _, _ => "(fuel)"
  | fuel + 1, Γ, t, σ =>
    let syn := fun (Γ : List Shape) (t : Src.Term) (e : SrcShape.Exp) =>
      SrcShape.synthT cert.insts cert.datas cert.lets cert.words cert.str cert.arrLists ls Γ t
        e
    if SrcShape.chkWith (syn Γ t) (SrcShape.isLam t) σ then "ok"
    else
      match t, σ with
      | .lam b _ body, .fn σ1 τ =>
        if b.propWhen.allowsBeta ls then explain src names cert ls fuel (σ1 :: Γ) body τ
        else "λ not applied at these levels"
      | .letE _ _ r _ v body, _ =>
        if r.irrAt ls then explain src names cert ls fuel (.irr :: Γ) body σ
        else
          match syn Γ v .none with
          | σv :: _ => explain src names cert ls fuel (σv :: Γ) body σ
          | [] => s!"let value {headName src names v} has no shape"
      | .app .., _ =>
        let (h, args) := t.spine
        let fs := match h with
          | .lam .. => []
          | _ => syn Γ h .none
        if fs.isEmpty then s!"head {headName src names h} has no shape in Γ {Γ.map showShape}"
        else
          let rec go : Nat → List Shape → List Src.Term.Arg → String
            | _, cur, [] =>
              s!"{headName src names h}: results {cur.map showShape}, wanted {showShape σ}"
            | i, cur, a :: rest =>
              if a.2.2.irrAt ls then
                let nxt := cur.filterMap fun s => match s with
                  | .fn .irr τ => some τ
                  | _ => none
                if nxt.isEmpty then
                  s!"{headName src names h}: argument {i} irrelevant, candidates {cur.map showShape}"
                else go (i + 1) nxt rest
              else
                let nxt := cur.filterMap fun s => match s with
                  | .fn σa τ =>
                    if SrcShape.chkWith (syn Γ a.1) (SrcShape.isLam a.1) σa then some τ else none
                  | _ => none
                if nxt.isEmpty then
                  let doms := cur.filterMap fun s => match s with
                    | .fn σa _ => some σa
                    | _ => none
                  let sub := match doms with
                    | d :: _ => explain src names cert ls fuel Γ a.1 d
                    | [] => "no function candidate"
                  s!"{headName src names h}: argument {i} ({headName src names a.1}, shapes \
                    {(syn Γ a.1 .none).map showShape}) fits no domain of {doms.map showShape}; \
                    in it: {sub}"
                else go (i + 1) nxt rest
          go 0 fs args
      | .proj _ i e, _ =>
        s!"proj {i} of {headName src names e} (shapes {(syn Γ e .none).map showShape}) is not \
          {showShape σ}"
      | .var i, _ => s!"variable #{i} has {(Γ[i]?).map showShape}, wanted {showShape σ}"
      | _, _ => s!"{headName src names t} is not {showShape σ}"

/-- Why an instance the decision refuses is refused, as far as a reading can tell: for a body,
the constants it names with no instance at their levels, and where its check fails. -/
def whyRefused (src : Src.Program) (names : Std.HashMap String Ixon.Address)
    (cert : SrcShape.Cert) (e : Src.CId × Src.Levels × Shape) : String :=
  match IxCC.SrcShape.Produce.bodyOf src e.1 with
  | some t =>
    let miss := missingIn cert.insts e.2.1 t []
    s!"body names without an instance: {miss.map fun (c, ls) => s!"{nameOf names src c}@{ls}"}; \
      check: {explain src names cert e.2.1 60 [] t e.2.2}"
  | none => "not a body"

/-- The checked source the certified plain-RC route's replay makes, and root 0's constant. -/
def compileSrc (ixe eqs rootName : String) :
    IO (Option (Src.Program × Src.CId × Std.HashMap String Ixon.Address)) := do
  let bytes ← IO.FS.readBinFile ixe
  let json ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile eqs))
  let env0 ← IO.ofExcept ((Ixon.V3.decodeAnonymousEnv bytes).mapError fun m => IO.userError m)
  let (json, roots) ← match Src.AutoHints.normalizeEquationsJson env0 json [rootName] with
    | .ok (k1, true) => pure (k1, ([] : List String))
    | .ok (j, false) => pure (j, [rootName])
    | .error m => IO.println s!"hints: {m}"; return none
  let inp ← match Recheck.ingress bytes json roots with
    | .ok i => pure i
    | .error e => IO.println s!"ingress: {e.render}"; return none
  let some (_, root) := inp.program.roots.head?
    | IO.println "ingress: no root"; return none
  let some roleTable := inp.env.bindingAddress
    | IO.println "ingress: the environment is not role-bound"; return none
  let cfg : Recheck.Config := ({} : Recheck.Config).forInput inp
  let certified ← match Compile.withRetry cfg (fun cfg => Compile.certify .on cfg inp) with
    | .ok c => pure c
    | .error e => IO.println s!"compile: {e.stage.name}: {e.code}: {e.message}"; return none
  let checked : Compile.Checked := { certified with inp, roleTable }
  let src := match checked.replay with
    | .zero _ a => a.src
    | .plain _ rc _ => rc.front.src
  let names := (Src.AutoHints.extractNamedMap env0).toOption.getD {}
  return some (src, root, names)

/-- Replace every `.arr e none` in a shape by `.nat` (an array operand that is a natural). -/
def arrToNat : Shape → Shape
  | .arr _ _ => .nat
  | .fn a b => .fn (arrToNat a) (arrToNat b)
  | σ => σ

/-- The program with the constant `c` rebound to the array primitive `op`. -/
def rebind (src : Src.Program) (c : Src.CId) (op : Src.ArrayOp) (thm : Src.CId) : Src.Program :=
  { src with table := { src.table with resolve := src.table.resolve.insert c (.array op thm) } }

/-- The decision with arrays on a program: the certificate, and whether root 0 is accepted. -/
def decideT (src : Src.Program) (root : Src.CId) : SrcShape.Cert × SrcShape.Cert × Bool × Bool :=
  let roots := src.roots.map (·.2)
  let sc0 := IxCC.SrcShape.Produce.mergeEntries 8 (IxCC.SrcShape.Produce.arrayifyCert src
    (IxCC.SrcShape.Produce.produceAllWith src roots 400 40000 false).1)
  let scT := IxCC.SrcShape.Produce.pruneT src 64 sc0
  let certT := SrcShape.certOkT src scT
  let rootT := match resTy src root with
    | some res => shapeRootB src scT root (arityOf src root) res
    | none => false
  (sc0, scT, certT, rootT)

/-- The tool's run on one closure. -/
def run (ixe eqs rootName label : String) (input : Option (List Nat)) (clock : Nat) :
    IO UInt32 := do
  let some (src, root, names) ← compileSrc ixe eqs rootName
    | IO.println s!"shapeT {label}: not compiled"; return 2
  let n := arityOf src root
  let res? := resTy src root
  let mut notes : List String := []
  -- the old decision, for reference
  let sc := SrcShape.Produce.produceAll src (src.roots.map (·.2))
  let oldCert := SrcShape.certOk src sc
  let oldRoot := match res? with
    | some res => shapeRootB src sc root n res
    | none => false
  notes := notes ++ [s!"old: certOk {oldCert}, shapeRoot {oldRoot} ({sc.insts.length} instances)"]
  -- the decision with arrays
  let (sc0, scT, certT, rootT) := decideT src root
  let accepted := certT && rootT
  let pruned := sc0.insts.filter fun e => !scT.insts.contains e
  let arrInsts := scT.insts.filter fun e => match src.table.resolveOf e.1 with
    | some (.array ..) => true
    | _ => false
  let limbInsts := scT.insts.filter fun e => match src.table.resolveOf e.1 with
    | some (.word _ op _) => op.isLimb
    | _ => false
  notes := notes ++
    [s!"new: certOkT {certT}, shapeRoot {rootT}, result {resName res?}, arity {n}; \
      {scT.insts.length} of {sc0.insts.length} instances kept ({pruned.length} pruned), \
      {scT.datas.length} data entries, {scT.words.length} word entries",
     s!"new: array instances accepted: {arrInsts.map fun e =>
        s!"{nameOf names src e.1} ({kindOf (src.table.resolveOf e.1)})"}",
     s!"new: limb word instances accepted: {limbInsts.map fun e =>
        s!"{nameOf names src e.1} ({kindOf (src.table.resolveOf e.1)})"}",
     s!"new: root instances proposed: {(sc0.insts.filter (·.1 == root)).map fun e =>
        showShape e.2.2}"]
  -- the instances refused before any cascade: the causes
  let bad1 := sc0.insts.filter fun e => !SrcShape.entryOkT src sc0 e.1 e.2.1 e.2.2
  notes := notes ++ [s!"new: {bad1.length} instances refused in the proposed certificate \
    (the rest of the {pruned.length} pruned follow from them)"] ++
    ((bad1.take 25).map fun e =>
      s!"new: refused {nameOf names src e.1} ({kindOf (src.table.resolveOf e.1)}) @{e.2.1} at \
        {short (showShape e.2.2) 240}; {short (whyRefused src names sc0 e) 1200}")
  -- the instances dropped by the cascade, read against the final certificate (when the root is)
  if !rootT then
    let cascade := pruned.filter fun e => !bad1.contains e
    notes := notes ++ ((cascade.take 25).map fun e =>
      s!"new: cascade {nameOf names src e.1} ({kindOf (src.table.resolveOf e.1)}) @{e.2.1} at \
        {short (showShape e.2.2) 240}; {short (whyRefused src names scT e) 1200}")
  -- (N1), (N2): instances under which F6a or F6w would be stuck
  let mut negBad : List String := []
  let mut negCount := 0
  for e in arrInsts do
    let σ' := arrToNat e.2.2
    if σ' != e.2.2 then
      negCount := negCount + 1
      if SrcShape.entryOkT src scT e.1 e.2.1 σ' then
        negBad := negBad ++ [s!"N1 accepted {nameOf names src e.1} at a Nat operand"]
    negCount := negCount + 1
    if SrcShape.entryOkT src scT e.1 [1] e.2.2 then
      negBad := negBad ++ [s!"N1 accepted {nameOf names src e.1} at levels [1]"]
  for (c, r) in src.table.resolve.toList do
    match r with
    | .word w op _ =>
      if op == .divWideQ || op == .divWideR then
        negCount := negCount + 1
        if SrcShape.entryOkT src scT c [] (arrows [.word w, .word w, .word w] (.word w)) then
          negBad := negBad ++ [s!"N2 accepted {nameOf names src c}"]
    | _ => pure ()
  notes := notes ++ [s!"negative N1/N2: {negCount} stuck-prone instances tried, \
    {negBad.length} accepted {negBad}"]
  -- (N3): the program with `Array.size` rebound to `Array.extract`
  let sizeEntry := src.table.resolve.toList.find? fun (_, r) => match r with
    | .array .size _ => true
    | _ => false
  let mut n3ok := true
  match sizeEntry with
  | some (c, .array _ thm) =>
    let mutant := rebind src c .extract thm
    let (_, _, mCert, mRoot) := decideT mutant root
    let refused := !(mCert && mRoot)
    if !refused then n3ok := false
    notes := notes ++ [s!"negative N3: {nameOf names src c} rebound to Array.extract: decision \
      certOkT {mCert}, shapeRoot {mRoot} ({if refused then "refused" else "ACCEPTED"})"]
    match input with
    | some ns =>
      if ns.length != n then
        notes := notes ++ [s!"negative N3: input {ns} is not of the root's arity {n}; runs skipped"]
      else
        let r0 := Src.run src clock root (ns.map Src.Value.lit)
        let r1 := Src.run mutant clock root (ns.map Src.Value.lit)
        let origOk := match r0 with
          | .stuck => false
          | _ => true
        let mutStuck := match r1 with
          | .stuck => true
          | _ => false
        if !(origOk && mutStuck) then n3ok := false
        notes := notes ++ [s!"negative N3: SrcEval at {ns}, clock {clock}: original \
          {renderResult r0}, mutant {renderResult r1}"]
    | none => pure ()
  | _ => notes := notes ++ ["negative N3: the program has no Array.size entry; skipped"]
  let negOk := negBad.isEmpty && n3ok
  let head := if accepted then
      s!"shapeT {label}: root shape accepted by certOkT (never stuck; traps allowed)"
    else s!"shapeT {label}: root shape refused by certOkT"
  IO.println head
  for l in notes do IO.println s!"  {l}"
  IO.println s!"  negative controls: {if negOk then "all refused" else "FAILED"}"
  return if !accepted then 1 else if !negOk then 3 else 0

end IxCCTests.IxMP.ShapeT
