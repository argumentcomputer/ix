import IxCCTests.Src.WordRules
import IxCC.Src.AutoHints
import IxCC.Recheck.Json

/-! Limb components a `word` entry names by statement (stage W-a, `Src.Table.statementWordOps`), on
`fixtures/ixon-v4/src-statement-words`: a named closure and `ix compile`'s own sidecar, with the
proposals below added by name (no pin names the subjects, and `ix compile` proposes only IxMP's).

* **Accepted**: the expected statement (`statementWordEqnType`) for two bodies of one function,
  each a `word .w64 mulWideHi` entry, through the table builder (`wordProposal` finds the operation
  by statement) and through the replay (`Table.validate`, `Table.ofCert`, and the certificate's
  JSON entry, which names the operation `IxCC.BigNat.mulWide64.hi`).
* **Refused**: true theorems that are near misses (the operands in the other order on either side,
  another statement of the function, the formula with notation, another function's equation,
  the equation at width 32, another subject's theorem), by the builder and by `checkWord` itself
  (also at width 32); and, past the kernel at the Src level, the right statement for another
  function proved by a non-standard axiom (`checkAxiomClosure`), an axiom as the subject, and the
  theorem read by its statement.
* **Meaning**: F6w on `mulWideHi` agrees with the subjects' own bodies run by SrcEval (the closure
  loaded again without the subjects' proposals, so that their bodies are annotated and admitted)
  on boundary words, and runs of the root agree with and without the entries; erasure emits the
  Lam word primitive. -/

namespace IxCCTests.Src.StatementWords

open IxCC IxCC.Src IxCCTests.Src
open IxCC.Sem (Result)

def dir : System.FilePath := fixtures / "src-statement-words"

def root : String := "StatementWords.entry"

/-- Accepted proposals: (subject, theorem). -/
def accepted : List (String × String) :=
  [("StatementWords.mulHi", "StatementWords.mulHi_eqn"),
   ("StatementWords.mulHiRev", "StatementWords.mulHiRev_eqn")]

/-- Refused proposals: (subject, theorem, what is wrong). -/
def refused : List (String × String × String) :=
  [("StatementWords.mulHi", "StatementWords.mulHi_eqn_swapped", "the operands in the other order on the left"),
   ("StatementWords.mulHi", "StatementWords.mulHi_eqn_rhsSwapped", "the operands in the other order on the right"),
   ("StatementWords.mulHi", "StatementWords.mulHi_comm", "another statement of the function"),
   ("StatementWords.mulHi", "StatementWords.mulHi_eqn_notation", "the formula with notation"),
   ("StatementWords.mulLo", "StatementWords.mulLo_eqn", "another function's equation"),
   ("StatementWords.mulHi32", "StatementWords.mulHi32_eqn", "the equation at width 32"),
   ("StatementWords.mulHiRev", "StatementWords.mulHi_eqn", "another subject's theorem")]

def m : Nat := Width.size .w64

/-- Boundary numbers, below and above the word size. -/
def bnd : List Nat :=
  [0, 1, 2, 0xFFFFFFFF, 0x100000000, 0x7FFFFFFFFFFFFFFF, 0x8000000000000000, m - 2, m - 1, m,
    2 ^ 65 + 3]

/-- The fixture loaded twice: with every proposal of `accepted` and `refused` added by name, and
with `ix compile`'s proposals only (no entry for the subjects, whose bodies are then annotated and
admitted, so that SrcEval runs them); the name map; `ix compile`'s proposals. -/
def loadAll : IO (Loaded × Loaded × Std.HashMap String Ixon.Address × Array Proposal) := do
  let bytes ← IO.FS.readBinFile (dir / "statement-words.ixe")
  let json ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile (dir / "statement-words.equations.json")))
  let env ← IO.ofExcept (Ixon.V3.decodeAnonymousEnv bytes)
  let names ← IO.ofExcept (AutoHints.extractNamedMap env)
  let hints ← IO.ofExcept (AutoHints.ofCompileEquationsJson env json [root])
  let addr : String → IO Ixon.Address := fun n => match names[n]? with
    | some a => pure a
    | none => throw (IO.userError s!"{n} is not in the fixture")
  let mut extra : Array Proposal := #[]
  for (s, t) in accepted ++ refused.map (fun (s, t, _) => (s, t)) do
    extra := extra.push { kind := .word, subject := ← addr s, theorem? := some (← addr t), name? := some s }
  let base := hints.proposals
  let loadWith := fun (props : Array Proposal) => match loadEnv {} env { hints with proposals := props } with
    | .ok l => pure l
    | .error d => throw (IO.userError s!"statement-words: refused ({d.code}: {d.message})")
  return (← loadWith (base ++ extra), ← loadWith base, names, base)

def run (a : Assert) : IO (List String) := do
  let (l, lOff, names, base) ← loadAll
  let p := l.program
  let index := Table.addrIndex p
  let idOf := fun (n : String) => (names[n]?).bind index.get?
  let some hiId := idOf "StatementWords.mulHi" | throw (IO.userError "mulHi not read")
  let some revId := idOf "StatementWords.mulHiRev" | throw (IO.userError "mulHiRev not read")
  let some loId := idOf "StatementWords.mulLo" | throw (IO.userError "mulLo not read")
  let some h32Id := idOf "StatementWords.mulHi32" | throw (IO.userError "mulHi32 not read")
  let some hiEqn := idOf "StatementWords.mulHi_eqn" | throw (IO.userError "mulHi_eqn not read")
  let some revEqn := idOf "StatementWords.mulHiRev_eqn" | throw (IO.userError "mulHiRev_eqn not read")
  -- accepted: two `word .w64 mulWideHi` entries, each with its own theorem
  let entries := WordRules.wordEntries p p.table
  expect a (entries.contains (hiId, .w64, .mulWideHi, hiEqn)) "mulHi is a word .w64 mulWideHi entry"
  expect a (entries.contains (revId, .w64, .mulWideHi, revEqn))
    "mulHiRev (another body, the same function) is a word .w64 mulWideHi entry"
  expect a (entries.all fun (c, _, _, _) => c != loId && c != h32Id)
    "mulLo and mulHi32 are not word entries"
  expectEq a (entries.filter (·.2.2.1 == .mulWideHi)).length 2 "two mulWideHi entries"
  -- the replay re-checks the built table, and the certificate's JSON entry reads back
  let (t0, _, _) := Table.build {} p (base ++ (accepted.filterMap fun (s, t) => do
    let sa ← names[s]?; let ta ← names[t]?
    pure { kind := .word, subject := sa, theorem? := some ta, name? := some s : Proposal }).toArray)
  let p0 := { p with table := t0 }
  expect a ((WordRules.wordEntries p0 t0).contains (hiId, .w64, .mulWideHi, hiEqn))
    "the builder alone makes the entry"
  match Table.validate {} p0, Table.ofCert {} p0 (Table.TableCert.ofTable t0) with
  | .ok (), .ok t1 =>
    expect a ((WordRules.wordEntries p0 t1).contains (hiId, .w64, .mulWideHi, hiEqn))
      "Table.validate and Table.ofCert accept the mulWideHi entry"
  | .error e, _ | _, .error e => expect a false s!"the replay refuses the built table: {e}"
  let j := Recheck.CertJson.entry (.word .w64 .mulWideHi hiEqn)
  expect a (match Recheck.CertJson.entry? j with
      | .ok (.word .w64 .mulWideHi t) => t == hiEqn
      | _ => false)
    s!"the certificate's JSON entry reads back: {j.compress}"
  -- refused, by the builder: no entry for the subject, a `word:` diagnostic
  for (s, t, what) in refused do
    let some sa := names[s]? | throw (IO.userError s!"{s} not in the fixture")
    let some ta := names[t]? | throw (IO.userError s!"{t} not in the fixture")
    let some sId := index.get? sa | throw (IO.userError s!"{s} not read")
    let prop : Proposal := { kind := .word, subject := sa, theorem? := some ta, name? := some s }
    let (t1, d1, _) := Table.build {} p (base.push prop)
    expect a ((WordRules.wordEntries p t1).all (·.1 != sId)) s!"refused ({what}): no entry for {s}"
    expect a (d1.any (·.message.startsWith "word:")) s!"refused ({what}): with a diagnostic"
  -- refused, by `checkWord` itself on `mulHi` (the operation named): every near miss of mulHi's
  for (s, t, what) in refused.filter (·.1 == "StatementWords.mulHi") do
    let some thm := idOf t | throw (IO.userError s!"{t} not read")
    expect a (match Table.checkWord {} p hiId .w64 .mulWideHi thm with
        | .error e => e == "word: the theorem does not state IxCC.BigNat.mulWide64.hi's equation"
        | .ok () => false)
      s!"checkWord refuses {s} with {t} ({what})"
  expect a (Table.checkWord {} p hiId .w64 .mulWideHi hiEqn matches .ok ())
    "checkWord accepts mulHi with mulHi_eqn"
  expect a (Table.checkWord {} p hiId .w32 .mulWideHi hiEqn matches .error _)
    "checkWord refuses mulWideHi at width 32"
  expect a (Table.checkWord { words := false } p hiId .w64 .mulWideHi hiEqn matches .error _)
    "checkWord refuses with words off"
  -- refused past the kernel, at the Src level
  let some ty := Table.statementWordEqnType p .mulWideHi loId | throw (IO.userError "no statement")
  let push := fun (p : Program) (d : Decl) =>
    let c := p.size
    let ad := Builder.fakeAddr (c + 1000000)
    (p.push { ref := .member ad 0, addr := ad, decl := d }, c)
  let (p1, ax) := push p (.axio false 0 ty)
  let (p2, bad) := push p1 (.defn .thm .safe 0 ty (.const ax []))
  expect a (Table.statementWordOp? p2 loId bad == some .mulWideHi) "the axiom's statement is mulWideHi's"
  expect a (match Table.checkWord {} p2 loId .w64 .mulWideHi bad with
      | .error e => e.startsWith "theorem depends on a non-standard axiom"
      | .ok () => false)
    "mulWideHi's statement for mulLo proved by a non-standard axiom is refused"
  let some subjTy := (Table.safeDefn? p loId).map (·.2.1) | throw (IO.userError "mulLo not safe")
  let (p3, fake) := push p (.axio false 0 subjTy)
  let some ty3 := Table.statementWordEqnType p3 .mulWideHi fake | throw (IO.userError "no statement")
  let (p4, ax4) := push p3 (.axio false 0 ty3)
  let (p5, thm5) := push p4 (.defn .thm .safe 0 ty3 (.const ax4 []))
  expect a (match Table.checkWord {} p5 fake .w64 .mulWideHi thm5 with
      | .error e => e.startsWith "word: the subject of"
      | .ok () => false)
    "an axiom as the subject is refused"
  let pb := { p with byStatement := p.byStatement.insert hiEqn }
  expect a (match Table.checkWord {} pb hiId .w64 .mulWideHi hiEqn with
      | .error e => e.startsWith "word: the equation was read by its statement"
      | .ok () => false)
    "the theorem read by its statement is refused"
  -- meaning: F6w against the subjects' bodies, run by SrcEval in the program loaded without the
  -- subjects' entries
  let pOff := lOff.program
  let indexOff := Table.addrIndex pOff
  expect a ((List.range pOff.size).all fun c => !(pOff.table.resolveOf c matches
      some (.word .w64 .mulWideHi _))) "without the proposals, no mulWideHi entry"
  let word := fun (q : Program) (n : Nat) => (q.mkWord? .w64 n).getD (.lit n)
  let mut cases := 0
  for x in bnd.filter (· < m) do
    for y in bnd.filter (· < m) do
      for n in ["StatementWords.mulHi", "StatementWords.mulHiRev"] do
        let some cOff := (names[n]?).bind indexOff.get? | throw (IO.userError s!"{n} not read")
        cases := cases + 1
        let rule := p.wordValue .w64 .mulWideHi [word p x, word p y]
        let body := WordRules.deltaRun pOff 100000 cOff [word pOff x, word pOff y]
        expect a (match rule, body with
            | .ok v, .ok v' => p.asWord? .w64 v == some (x * y / m) && pOff.asWord? .w64 v' == some (x * y / m)
            | _, _ => false)
          s!"F6w and the body of {n} agree on {x} {y}: {outcome rule}, {outcome body}"
  -- runs of the root, with and without the entries, against the formula
  let rootOf : Program → IO CId := fun q => match q.roots.head? with
    | some (_, c) => pure c
    | none => throw (IO.userError "no root")
  let rootId ← rootOf p
  let rootOff ← rootOf pOff
  for x in bnd do
    for y in bnd do
      for op in [0, 1] do
        let rOn ← runRoot p 100000 rootId [op, x, y]
        let rOff ← runRoot pOff 100000 rootOff [op, x, y]
        let expected := x % m * (y % m) / m
        expectEq a (natOf rOn) (some expected) s!"entry {op} {x} {y}, with the entries"
        expectEq a (natOf rOff) (some expected) s!"entry {op} {x} {y}, without"
  -- erasure emits the Lam word primitive
  match IxCC.Lam.erase p l.checked with
  | .ok (L, _) =>
    expect a ((WordRules.lamWords L).contains (.w64, .mulWideHi))
      "erasure emits mulWideHi as a Lam word primitive"
  | .error e => expect a false s!"erasure declines: {e.code}: {e.message}"
  return [s!"2 mulWideHi entries by statement; {refused.length} near misses refused; \
    {cases} F6w cases against the bodies"]

end IxCCTests.Src.StatementWords
