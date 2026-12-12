import IxCCTests.Grounding.Run
import IxCCTests.Corpus.Manifest
import IxCC.Src.Relevance.Check

/-! # `tests-grounding`: step C, a `let` in a run term

The kernel stores a run term's ζ-reduct, and the check's correspondence (`valueCorr`, `eqnCorr`:
`corrSB []`, `TermCorrS` decided) relates the Src term with its `let`s to it through a
substitution: a live `let`'s variable stands for its value's copy, which must occur with no binder
between; a dead `let`'s for nothing; a `let` whose variable meets its copy only under a binder (a
"deep" `let`) is refused, but for the closure-capture shape (since step C's `letClo`: the `let`'s
body is a λ and the copy, lifted past it, occurs in the λ's body with no binder between).

* **The corpus.** Of the 67 constants of the corpus closures whose run term the let-free
  correspondence (`termCorrB`) refuses, `corrSB []` accepts 61, by closure (`expectCorr`, the
  table `zetaTable`); it refuses 3 for a string literal (`phase1-decline/strings` c262,
  `phase1-decline/panic` c363 and c322, numbered c359 and c318 before the closures were refrozen with
  their word equations: step S) and 3 for a deep `let` (`phase2-arity/arity` c597,
  `phase2-closures/closures` c272 and c19), each asserted by name with its reason; since the
  closure-capture case it accepts 63 and refuses one deep `let`, `closures` c19 (the minor-premise
  shape: the copy in a `match`'s minor premise), so `arity` passes the check; since the witness case
  (`IxCCTests.Grounding.LetWit`) it accepts 64 and refuses no deep `let`. The three closures
  step C unlocked (`fields254`, `machines`, `natural`) are checked with the accepted closures
  (`IxCCTests.Grounding.NoCanon`); here, the other eleven closures' false conjuncts, by name
  (`arity`: none).
* **Planted, on `fib`'s root** (its stored value and run term unchanged otherwise): a live `let`
  around the value (`let x := v; x`) and a dead one (`let x := 99; v`) are accepted, every conjunct
  true, and SrcEval still reads back `55`; the live `let`'s value replaced by a term that does not
  correspond to its copy is refused at `valueCorr` alone. A `let` whose variable occurs only under
  a λ (`let x := v; λ _. x` against the stored `λ _. v`) was refused at `valueCorr` alone, as deep;
  it is the closure-capture shape, so since that case it is accepted, every conjunct true, while
  the live case alone (`corrSBLive`, the decider as it was before) still refuses it (attributed: it
  accepts `fib`'s root unplanted, and `corrSBClo`, with the closure-capture case, accepts the plant).
  Three plants
  stay refused at `valueCorr` alone: the copy under a second binder (`let x := v; λ _ _. x`), a body
  that is not a λ (`let x := v; (λ _. x) 0`), and a copy that is not the value
  (`let x := v; λ _. x` against the stored `λ _. 7`).
-/

namespace IxCCTests.Grounding.Zeta

open IxCC IxCC.Grounding IxCCTests.Grounding
open IxCC.Src (Term CId Value)
open IxCCTests.Src (Assert expect)

/-- Does a Src term hold a string literal? -/
def hasStrLit : Term → Bool
  | .strLit _ => true
  | .app f a _ _ => hasStrLit f || hasStrLit a
  | .lam _ d b | .pi _ d b => hasStrLit d || hasStrLit b
  | .letE _ _ _ t v b => hasStrLit t || hasStrLit v || hasStrLit b
  | .proj _ _ e => hasStrLit e
  | _ => false

/-- Does the check meet a deep `let` (its variable's copy occurs only under a binder), walking as
`corrSB` walks? -/
def deepLet : Term → KExpr → Bool
  | .app f a _ _, .app f' a' => deepLet f f' || deepLet a a'
  | .lam _ d b, .lam d' b' _ => deepLet d d' || deepLet b b'
  | .pi _ d c, .forallE d' c' _ => deepLet d d' || deepLet c c'
  | .proj _ _ x, .proj _ _ x' => deepLet x x'
  | .letE _ _ _ _ v b, e =>
    match zcopy b e with
    | some v' => !subAt0B v' e || deepLet v v' || deepLet b e
    | none => deepLet b e
  | _, _ => false

/-- What the substitution check does on a closure: of the constants of `Sl` whose run pair the
let-free correspondence refuses, the number `corrSB []` accepts, and those it refuses, each with
its reason (`deep`, `string`, or `other`). -/
def corrOf (i : Input) : Nat × List (CId × String) := Id.run do
  let mut ok := 0
  let mut bad : List (CId × String) := []
  for c in i.Sl do
    for (t, e) in runPairsB i.src i.env i.κ c do
      if termCorrB i.κ (i.lpsOf c) t e then continue
      if corrSB i.κ (i.lpsOf c) [] t e then ok := ok + 1
      else
        let why := if deepLet t e then "deep" else if hasStrLit t then "string" else "other"
        bad := bad ++ [(c, why)]
  return (ok, bad)

/-- **The decider before the closure-capture case** (test-only, `corrSB` as landed with step C):
a copy not at depth 0 refused. -/
def corrSBLive (κ : CId → KKey) (lps : List Nat) : Sig → Term → KExpr → Bool
  | σ, .var i, e => match σ[i]? with | some (some e') => decide (e' = e) | _ => false
  | _, .sort u, .sort l => univCorrB lps u l
  | _, .const c us, .const k ls =>
    decide (k = κ c) && us.length == ls.length && (us.zip ls).all fun (u, l) => univCorrB lps u l
  | σ, .app f a _ _, .app f' a' => corrSBLive κ lps σ f f' && corrSBLive κ lps σ a a'
  | σ, .lam _ d b, .lam d' b' _ => corrSBLive κ lps σ d d' && corrSBLive κ lps (liftσ σ) b b'
  | σ, .pi _ d c, .forallE d' c' _ =>
    corrSBLive κ lps σ d d' && corrSBLive κ lps (liftσ σ) c c'
  | σ, .proj s i x, .proj k j x' => decide (k = κ s) && i == j && corrSBLive κ lps σ x x'
  | _, .natLit n, .lit (.natVal m) => n == m
  | σ, .letE _ _ _ _ v b, e =>
    match zcopy b e with
    | some v' => subAt0B v' e && corrSBLive κ lps σ v v' && corrSBLive κ lps (some v' :: σ) b e
    | none => corrSBLive κ lps (none :: σ) b e
  | _, _, _ => false

/-- **The decider as landed with step C** (test-only, `corrSB` before the witness shape): a copy
not at depth 0 only in the closure-capture shape. -/
def corrSBClo (κ : CId → KKey) (lps : List Nat) : Sig → Term → KExpr → Bool
  | σ, .var i, e => match σ[i]? with | some (some e') => decide (e' = e) | _ => false
  | _, .sort u, .sort l => univCorrB lps u l
  | _, .const c us, .const k ls =>
    decide (k = κ c) && us.length == ls.length && (us.zip ls).all fun (u, l) => univCorrB lps u l
  | σ, .app f a _ _, .app f' a' => corrSBClo κ lps σ f f' && corrSBClo κ lps σ a a'
  | σ, .lam _ d b, .lam d' b' _ => corrSBClo κ lps σ d d' && corrSBClo κ lps (liftσ σ) b b'
  | σ, .pi _ d c, .forallE d' c' _ =>
    corrSBClo κ lps σ d d' && corrSBClo κ lps (liftσ σ) c c'
  | σ, .proj s i x, .proj k j x' => decide (k = κ s) && i == j && corrSBClo κ lps σ x x'
  | _, .natLit n, .lit (.natVal m) => n == m
  | σ, .letE _ _ _ _ v b, e =>
    match zcopy b e with
    | some v' =>
      (if subAt0B v' e then corrSBClo κ lps σ v v'
        else cloShapeB b e v' &&
          corrSBClo κ lps (σ.map (·.map (Ix.Kernel.Expr.liftLooseBVars 1 0))) v
            (v'.liftLooseBVars 1 0)) &&
        corrSBClo κ lps (some v' :: σ) b e
    | none => corrSBClo κ lps (none :: σ) b e
  | _, _, _ => false

/-- The constants of `Sl` with a run pair the check's decider accepts and the decider as landed
with step C (`corrSBClo`) refuses: those the witness case alone accepts. -/
def witConsts (i : Input) : List CId :=
  i.Sl.filter fun c => (runPairsB i.src i.env i.κ c).any fun (t, e) =>
    corrSB i.κ (i.lpsOf c) [] t e && !corrSBClo i.κ (i.lpsOf c) [] t e

/-- The constants of `Sl` with a run pair the decider as landed with step C accepts and the check's
decider refuses (none: the witness case only accepts more). -/
def lostConsts (i : Input) : List CId :=
  i.Sl.filter fun c => (runPairsB i.src i.env i.κ c).any fun (t, e) =>
    corrSBClo i.κ (i.lpsOf c) [] t e && !corrSB i.κ (i.lpsOf c) [] t e

/-- The constants the witness case alone accepts, by closure (none elsewhere). -/
def witExpected : List (String × List CId) :=
  [("phase2-closures/closures", [48]), ("src-words", [60, 1015, 606, 1068])]

/-- The closures holding the 67 constants: label, the number `corrSB []` accepts, the refused
ones with their reasons. -/
def zetaTable : List (String × Nat × List (CId × String)) :=
  [("bench-k1/sum-loop", 3, []), ("bench-k1/collatz", 3, []), ("bench-k1/prime-count", 3, []),
   ("phase1-scalar/scalar", 12, []), ("phase1-boundary/fields254", 1, []),
   ("phase1-resource/resource", 4, []), ("phase1-decline/loops", 4, []),
   ("phase1-decline/strings", 7, [(1439, "string")]),
   ("phase1-decline/panic", 2, [(257, "string"), (181, "string")]),
   ("phase2-closures/closures", 6, []),
   ("phase1-machines/machines", 3, []), ("phase1-machines/natural", 4, []),
   ("phase2-arity/arity", 1, []),
   ("fixtures/ixon-v4/src-diag/diag", 11, [])]

/-- Assert a closure's line of `zetaTable`; the number accepted. -/
def expectCorr (a : Assert) (label : String) (i : Input) : IO Nat := do
  let some (_, n, bad) := zetaTable.find? (·.1 == label) | return 0
  let (ok, bad') := corrOf i
  expect a (ok == n && bad'.length == bad.length && bad.all bad'.contains)
    s!"zeta: {label}: corrSB accepts {ok} (expected {n}), refuses {bad'} (expected {bad})"
  return ok

/-- The false conjuncts of the eleven closures of `zetaTable` the check refused when step C landed
(`arity`: none since the closure-capture case). -/
def refusedTable : List (String × List String) :=
  [("bench-k1/sum-loop", ["eqnShape"]), ("bench-k1/collatz", ["eqnShape"]),
   ("bench-k1/prime-count", ["eqnShape"]), ("phase1-scalar/scalar", ["eqnShape"]),
   ("phase1-resource/resource", ["eqnShape"]),
   ("phase1-decline/loops", ["eqnShape"]),
   -- `proj` dropped by IxMP lane R task 3: the structure it refused has only proof fields (`projPropB`);
   -- `recShape` added by S1-10 (`Table.Check.checkAxiomClosure` tightening `allStandard` for `byStatement`),
   -- which refuses `ByteArray.utf8Decode?.go` eqn proposals and leaves `Nat.rec` reachable in `strings`;
   -- `strs`: the closure holds string literals with `String.ofByteArray` pinned (E9), which this
   -- family refuses.
   ("phase1-decline/strings",
     ["noWord", "recShape", "caseRec", "valueCorr", "caseShape", "caseProg", "strs"]),
   -- `String.Internal.append` is allowlisted in `Pinned.dr4OpaqueByValuePins` (DR4 `panic!` admission),
   -- so `groundCheck`'s Phase-1 `notOpaque` conjunct also rejects `phase1-decline/panic`;
   -- `strs`: the panic message is a string literal, as in `strings`.
   ("phase1-decline/panic", ["noWord", "notOpaque", "valueCorr", "strs"]),
   ("phase2-closures/closures", ["caseRec", "caseShape"]),
   ("phase2-arity/arity", []),
   ("fixtures/ixon-v4/src-diag/diag",
     ["recShape", "notOpaque", "proj", "caseShape", "caseProg"])]

def familyFiles : List String :=
  ["fixtures/ixon-v4/bench-k1/corpus.json", "fixtures/corpus/phase1-scalar/corpus.json",
   "fixtures/corpus/phase1-resource/corpus.json", "fixtures/corpus/phase1-decline/corpus.json",
   "fixtures/corpus/phase2-closures/corpus.json", "fixtures/corpus/phase2-arity/corpus.json"]

/-- The eleven refused closures, with their non-declined roots (`diag`: all). -/
def jobs : IO (List (String × String × List String)) := do
  let mut out := []
  for f in familyFiles do
    let fam ← IxCCTests.Corpus.Family.read f
    for fx in fam.fixtures do
      let label := s!"{fam.family}/{fx.name}"
      if !(refusedTable.any (·.1 == label)) then continue
      let roots := fx.roots.filter (·.decline.isNone) |>.map (·.name)
      let roots := if roots.isEmpty then fx.roots.map (·.name) else roots
      out := out ++ [(label, s!"{fam.directory}/{fx.closure.path.replace ".ixe" ""}", roots)]
  let d := "fixtures/ixon-v4/src-diag/diag"
  return out ++ [(d, d, [])]

/-- The root's value made `w` in the program (the stored value `val` in the reading). -/
def setRoot (i : Input) (w : Term) (val? : Option KExpr := none) : Option Input := do
  let some (.defn k s lv ty _) := i.src.decl? i.rootId | none
  let env := match val? with
    | some val => mapConst i.env (i.κ i.rootId) fun
        | .defnInfo cv _ h => .defnInfo cv val h
        | ci => ci
    | none => i.env
  some { i with src := i.src.setDecl i.rootId (.defn k s lv ty w), env }

/-- SrcEval on `fib`'s root at `10`, read back. -/
def fibOut (i : Input) : Option IxCC.Sem.Obs :=
  match IxCC.Src.run i.src 100000 i.rootId [.lit 10] with
  | .ok v => IxCC.Src.readbackAll i.src v
  | _ => none

def run : IO Bool := do
  let a : Assert ← IO.mkRef 0
  try
    let js ← jobs
    expect a (js.length == 11) s!"zeta: {js.length} refused closures found, expected 11"
    let mut total := 0
    for (label, stem, roots) in js do
      let (i, _) ← loadClosure label stem roots
      total := total + (← expectCorr a label i)
      let f := failing i
      let some (_, exp) := refusedTable.find? (·.1 == label) | throw (IO.userError label)
      expect a (f == exp) s!"zeta: {label}: false conjuncts {f}, expected {exp}"
    -- the recorded expectations moved with the witness shape (was: 55, closures c19 refused as
    -- deep, closures' false conjuncts with `eqnCorr`)
    expect a (total == 56)
      s!"zeta: corrSB accepts {total} constants of the eleven closures, expected 56"
    IO.println s!"zeta: corrSB [] accepts {total} of the constants the let-free check refuses in \
      the eleven closures (the other 8 of 64 in fields254, machines, natural); refused: strings \
      c1439, panic c257 c181 (string literals); closures c48 (the minor-premise shape) accepted by \
      the witness case; the eleven closures' false conjuncts as expected (arity: none)"
    -- planted, on `fib`'s root
    let some fs := subjects.head? | throw (IO.userError "no subject")
    let (fi, _) ← load fs
    let some (.defn _ _ _ _ v) := fi.src.decl? fi.rootId | throw (IO.userError "fib: no root value")
    let some (.defnInfo _ val _) := fi.env.find? (fi.κ fi.rootId)
      | throw (IO.userError "fib: no stored root value")
    let lt (x b : Term) : Term := .letE false (.value .many) default (.sort .zero) x b
    let liftV := IxCC.Src.Relevance.Check.Canonical.liftTerm 1 0 v
    let some live := setRoot fi (lt v (.var 0)) | throw (IO.userError "fib: live")
    let some dead := setRoot fi (lt (.natLit 99) liftV) | throw (IO.userError "fib: dead")
    let some wrong := setRoot fi (lt (.natLit 7) (.var 0)) | throw (IO.userError "fib: wrong")
    let some deep := setRoot fi (lt v (.lam default (.sort .zero) (.var 1)))
        (some (.lam (.sort .zero) val bmN)) | throw (IO.userError "fib: deep")
    expect a ((failing live).isEmpty && fibOut live == some (.nat 55))
      s!"zeta: fib, a live let around the root's value: false conjuncts {failing live}, read back {repr (fibOut live)}"
    expect a ((failing dead).isEmpty && fibOut dead == some (.nat 55))
      s!"zeta: fib, a dead let before the root's value: false conjuncts {failing dead}, read back {repr (fibOut dead)}"
    expect a (failing wrong == ["valueCorr"])
      s!"zeta: fib, a live let whose value is not its copy: false conjuncts {failing wrong}"
    let deepRun := (runPairsB deep.src deep.env deep.κ deep.rootId).all fun (t, e) => deepLet t e
    -- the recorded expectation flipped with step C's closure-capture case: this plant is that
    -- shape (was: `failing deep == ["valueCorr"]`); the live case alone still refuses it
    let deepLive := (runPairsB deep.src deep.env deep.κ deep.rootId).all fun (t, e) =>
      !corrSBLive deep.κ (deep.lpsOf deep.rootId) [] t e
    -- attributed (GA): the live case alone accepts `fib`'s root unplanted, the plant changed the run
    -- term it reads, and the decider with the closure-capture case (`corrSBClo`) accepts the plant:
    -- the live case's refusal is the closure-capture shape's
    let liveFib := (runPairsB fi.src fi.env fi.κ fi.rootId).all fun (t, e) =>
      corrSBLive fi.κ (fi.lpsOf fi.rootId) [] t e
    let deepChanged := (runPairsB fi.src fi.env fi.κ fi.rootId).map (·.2) !=
      (runPairsB deep.src deep.env deep.κ deep.rootId).map (·.2)
    let deepClo := (runPairsB deep.src deep.env deep.κ deep.rootId).all fun (t, e) =>
      corrSBClo deep.κ (deep.lpsOf deep.rootId) [] t e
    expect a ((failing deep).isEmpty && deepRun && liveFib && deepChanged && deepLive && deepClo)
      s!"zeta: fib, a let used only under a λ (the closure-capture shape): false conjuncts \
        {failing deep}, deep {deepRun}; the live case alone accepts fib's root unplanted {liveFib}, \
        the run term changed {deepChanged}, the live case alone refuses the plant {deepLive}, with \
        the closure-capture case accepts it {deepClo}"
    let some deep2 := setRoot fi (lt v (.lam default (.sort .zero) (.lam default (.sort .zero) (.var 2))))
        (some (.lam (.sort .zero) (.lam (.sort .zero) val bmN) bmN)) | throw (IO.userError "fib: deep2")
    expect a (failing deep2 == ["valueCorr"])
      s!"zeta: fib, a let whose copy is under a second binder: false conjuncts {failing deep2}"
    let some notLam := setRoot fi
        (lt v (.app (.lam default (.sort .zero) (.var 1)) (.natLit 0) default default))
        (some (.app (.lam (.sort .zero) val bmN) (litE 0))) | throw (IO.userError "fib: notLam")
    expect a (failing notLam == ["valueCorr"])
      s!"zeta: fib, a let whose body is not a λ: false conjuncts {failing notLam}"
    let some notCopy := setRoot fi (lt v (.lam default (.sort .zero) (.var 1)))
        (some (.lam (.sort .zero) (litE 7) bmN)) | throw (IO.userError "fib: notCopy")
    expect a (failing notCopy == ["valueCorr"])
      s!"zeta: fib, a closure-capture let whose copy is not the value: false conjuncts \
        {failing notCopy}"
    IO.println "zeta: fib: a live let around the root's value and a dead one before it: every \
      conjunct true, SrcEval reads back 55; the live let's value not its copy: valueCorr alone \
      false; a let used only under a λ (the closure-capture shape): every conjunct true, the live \
      case alone refusing it; refused at valueCorr alone: the copy under a second binder, a body \
      that is not a λ, a copy that is not the value"
    IO.println s!"tests-grounding (zeta): {← a.get} assertions passed"
    return true
  catch error =>
    IO.eprintln s!"FAIL: grounding (zeta): {error}"
    return false

end IxCCTests.Grounding.Zeta
