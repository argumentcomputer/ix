import IxCCTests.Src.WordRules
import IxCC.Src.AutoHints
import IxCC.Recheck.Codec.Cert
import IxCC.Recheck.Readback
import IxCC.Rt.Rc.View

/-! Limb components a `word` entry names by statement (stages W-a and W-b,
`Src.Table.statementWordOps`), on `fixtures/ixon-v4/src-statement-words`: a named closure and
`ix compile`'s own sidecar, with the proposals below added by name (no pin names the subjects, and
`ix compile` proposes only IxMP's).

* **Accepted**: the expected statement (`statementWordEqnType`) for two bodies of `mulWideHi` and
  for each of the four carry components (`addCarryLo`, `addCarryOut`, `subBorrowLo`,
  `subBorrowOut`, ternary, word carry), each a `word .w64 op` entry, through the table builder
  (`wordProposal` finds the operation by statement) and through the replay (`Table.validate`,
  `Table.ofCert`, and the certificate's binary entries, which name the operations by their index
  in `Recheck.Codec.wordOps`).
* **Refused**: true theorems that are near misses (the operands in the other order on either side,
  the carry operand in another position, another statement of the function, the formula with
  notation, another function's equation, the equation at width 32, another subject's theorem), by
  the builder and by `checkWord` itself; `checkWord` also refuses a theorem offered for another
  operation (the low word's for the carry out and the reverse, addition's for subtraction) and the
  width 32; and, past the kernel at the Src level, the right statement for another function proved by
  a non-standard axiom (`checkAxiomClosure`), an axiom as the subject, and the theorem read by its
  statement, for `mulWideHi` and for a carry component.
* **Meaning**: F6w on each operation agrees with the subjects' own bodies run by SrcEval (the
  closure loaded again without the subjects' proposals, so that their bodies are annotated and
  admitted) on boundary words and carries `0`, `1` and full words; runs of the root agree with and
  without the entries; erasure emits the Lam word primitives. -/

namespace IxCCTests.Src.StatementWords

open IxCC IxCC.Src IxCCTests.Src
open IxCC.Sem (Result)

def dir : System.FilePath := fixtures / "src-statement-words"

def root : String := "StatementWords.entry"

/-- Accepted proposals: (subject, theorem, operation). -/
def accepted : List (String × String × WordOp) :=
  [("StatementWords.mulHi", "StatementWords.mulHi_eqn", .mulWideHi),
   ("StatementWords.mulHiRev", "StatementWords.mulHiRev_eqn", .mulWideHi),
   ("StatementWords.addLo", "StatementWords.addLo_eqn", .addCarryLo),
   ("StatementWords.addOut", "StatementWords.addOut_eqn", .addCarryOut),
   ("StatementWords.subLo", "StatementWords.subLo_eqn", .subBorrowLo),
   ("StatementWords.subOut", "StatementWords.subOut_eqn", .subBorrowOut)]

/-- Refused proposals: (subject, theorem, what is wrong). -/
def refused : List (String × String × String) :=
  [("StatementWords.mulHi", "StatementWords.mulHi_eqn_swapped", "the operands in the other order on the left"),
   ("StatementWords.mulHi", "StatementWords.mulHi_eqn_rhsSwapped", "the operands in the other order on the right"),
   ("StatementWords.mulHi", "StatementWords.mulHi_comm", "another statement of the function"),
   ("StatementWords.mulHi", "StatementWords.mulHi_eqn_notation", "the formula with notation"),
   ("StatementWords.mulLo", "StatementWords.mulLo_eqn", "another function's equation"),
   ("StatementWords.mulHi32", "StatementWords.mulHi32_eqn", "the equation at width 32"),
   ("StatementWords.mulHiRev", "StatementWords.mulHi_eqn", "another subject's theorem"),
   ("StatementWords.addLo", "StatementWords.addLo_eqn_swapped", "a carry component's addends in the other order"),
   ("StatementWords.addLoCarryFirst", "StatementWords.addLoCarryFirst_eqn", "the carry operand first"),
   ("StatementWords.addLo", "StatementWords.addLo_eqn_notation", "a carry component's formula with notation"),
   ("StatementWords.addOut", "StatementWords.addLo_eqn", "the low word's theorem for the carry out's subject")]

/-- `checkWord` with a theorem offered for another operation: (subject, theorem, operation named,
what is wrong). -/
def wrongOp : List (String × String × WordOp × String) :=
  [("StatementWords.addLo", "StatementWords.addLo_eqn", .addCarryOut, "the low word's equation offered for the carry out"),
   ("StatementWords.addOut", "StatementWords.addOut_eqn", .addCarryLo, "the carry out's equation offered for the low word"),
   ("StatementWords.addLo", "StatementWords.addLo_eqn", .subBorrowLo, "addition's equation offered for subtraction"),
   ("StatementWords.addOut", "StatementWords.addOut_eqn", .subBorrowOut, "the carry out's equation offered for the borrow out"),
   ("StatementWords.subLo", "StatementWords.subLo_eqn", .addCarryLo, "subtraction's equation offered for addition"),
   ("StatementWords.mulHi", "StatementWords.mulHi_eqn", .addCarryLo, "the high word's equation offered for a carry component")]

def m : Nat := Width.size .w64

/-- Boundary numbers, below and above the word size. -/
def bnd : List Nat :=
  [0, 1, 2, 0xFFFFFFFF, 0x100000000, 0x7FFFFFFFFFFFFFFF, 0x8000000000000000, m - 2, m - 1, m,
    2 ^ 65 + 3]

/-- Carries in: none, one, and full words. -/
def carries : List Nat := [0, 1, 2, m - 1]

/-- The carry in a word stands for. -/
def cin (c : Nat) : Nat := if c % m = 0 then 0 else 1

/-- Each entry code's meaning on `x y c` (reduced to words), as in the fixture's `entry`. -/
def expected (op x y c : Nat) : Nat :=
  let x := x % m
  let y := y % m
  if op == 0 || op == 1 then x * y / m
  else if op == 4 || op == 8 then (x + y + cin c) % m
  else if op == 5 then (x + y + cin c) / m
  else if op == 6 then (m + x - (y + cin c)) % m
  else if op == 7 then 1 - (m + x - (y + cin c)) / m
  else 0

/-- The fixture loaded twice: with every proposal of `accepted` and `refused` added by name, and
with non-statement-word auto-discovered proposals only (no entry for the subjects, whose bodies
are then annotated and admitted, so that SrcEval runs them); the name map; the base proposals. -/
def loadAll : IO (Loaded × Loaded × Std.HashMap String Ixon.Address × Array Proposal) := do
  let bytes ← IO.FS.readBinFile (dir / "statement-words.ixe")
  let env ← IO.ofExcept (Ixon.V3.decodeAnonymousEnv bytes)
  let names ← IO.ofExcept (AutoHints.extractNamedMap env)
  let roots ← IO.ofExcept (AutoHints.resolveRoots env [root])
  let addr : String → IO Ixon.Address := fun n => match names[n]? with
    | some a => pure a
    | none => throw (IO.userError s!"{n} is not in the fixture")
  let mut extra : Array Proposal := #[]
  let mut subjectAddrs : Array Ixon.Address := #[]
  for (s, t) in accepted.map (fun (s, t, _) => (s, t)) ++ refused.map (fun (s, t, _) => (s, t)) do
    let sa ← addr s
    subjectAddrs := subjectAddrs.push sa
    extra := extra.push { kind := .word, subject := sa, theorem? := some (← addr t), name? := some s }
  let pins ← match KernelFront.accept env with
    | .ok accepted => pure (KernelFront.pinsOfTable accepted.table)
    | .error e => throw (IO.userError e.render)
  let discovered := AutoHints.discover env pins
  let base := discovered.filter fun p => !(p.kind == .word && subjectAddrs.contains p.subject)
  let loadWith := fun (props : Array Proposal) => match loadEnv {} env { roots, proposals := props } with
    | .ok l => pure l
    | .error d => throw (IO.userError s!"statement-words: refused ({d.code}: {d.message})")
  return (← loadWith (base ++ extra), ← loadWith base, names, base)

def run (a : Assert) : IO (List String) := do
  let (l, lOff, names, base) ← loadAll
  let p := l.program
  let index := Table.addrIndex p
  let idOf := fun (n : String) => (names[n]?).bind index.get?
  let need : String → IO CId := fun n => match idOf n with
    | some c => pure c
    | none => throw (IO.userError s!"{n} not read")
  let hiId ← need "StatementWords.mulHi"
  let loId ← need "StatementWords.mulLo"
  let h32Id ← need "StatementWords.mulHi32"
  let cfId ← need "StatementWords.addLoCarryFirst"
  let hiEqn ← need "StatementWords.mulHi_eqn"
  let addLoId ← need "StatementWords.addLo"
  let addLoEqn ← need "StatementWords.addLo_eqn"
  -- accepted: one `word .w64 op` entry per subject, each with its own theorem
  let entries := WordRules.wordEntries p p.table
  for (s, t, op) in accepted do
    let c ← need s
    let thm ← need t
    expect a (entries.contains (c, .w64, op, thm)) s!"{s} is a word .w64 {op.leanName .w64} entry"
  expect a (entries.all fun (c, _, _, _) => c != loId && c != h32Id && c != cfId)
    "mulLo, mulHi32 and addLoCarryFirst are not word entries"
  expectEq a (entries.filter (fun e => statementOps.contains e.2.2.1)).length accepted.length
    "one entry per accepted proposal, no other"
  -- the replay re-checks the built table, and the certificate's entries read back from their encoding
  let props := accepted.filterMap fun (s, t, _) => do
    let sa ← names[s]?; let ta ← names[t]?
    pure { kind := .word, subject := sa, theorem? := some ta, name? := some s : Proposal }
  let (t0, _, _) := Table.build {} p (base ++ props.toArray)
  let p0 := { p with table := t0 }
  let built := WordRules.wordEntries p0 t0
  expect a (accepted.all fun (s, t, op) => match idOf s, idOf t with
      | some c, some thm => built.contains (c, .w64, op, thm)
      | _, _ => false)
    "the builder alone makes every entry"
  match Table.validate {} p0, Table.ofCert {} p0 (Table.TableCert.ofTable t0) with
  | .ok (), .ok t1 =>
    expect a (accepted.all fun (s, t, op) => match idOf s, idOf t with
        | some c, some thm => (WordRules.wordEntries p0 t1).contains (c, .w64, op, thm)
        | _, _ => false)
      "Table.validate and Table.ofCert accept every entry"
  | .error e, _ | _, .error e => expect a false s!"the replay refuses the built table: {e}"
  for op in Table.statementWordOps do
    let bytes : ByteArray := ⟨(Recheck.Codec.putEntry (.word .w64 op hiEqn)).toArray⟩
    expect a (match Recheck.Codec.decodeAll Recheck.Codec.getEntry bytes with
        | some (.word .w64 op' t) => op' == op && t == hiEqn
        | _ => false)
      s!"the certificate's entry reads back from its encoding: {bytes.data}"
  -- refused, by the builder: no entry for the subject, a `word:` diagnostic
  for (s, t, what) in refused do
    let some sa := names[s]? | throw (IO.userError s!"{s} not in the fixture")
    let some ta := names[t]? | throw (IO.userError s!"{t} not in the fixture")
    let some sId := index.get? sa | throw (IO.userError s!"{s} not read")
    let prop : Proposal := { kind := .word, subject := sa, theorem? := some ta, name? := some s }
    let (t1, d1, _) := Table.build {} p (base.push prop)
    expect a ((WordRules.wordEntries p t1).all (·.1 != sId)) s!"refused ({what}): no entry for {s}"
    expect a (d1.any (·.message.startsWith "word:")) s!"refused ({what}): with a diagnostic"
  -- refused, by `checkWord` itself on the operation named: every near miss of mulHi's and addLo's
  for (s, t, what) in refused.filter (fun e => e.1 == "StatementWords.mulHi" || e.1 == "StatementWords.addLo") do
    let c ← need s
    let thm ← need t
    let op : WordOp := if s == "StatementWords.mulHi" then .mulWideHi else .addCarryLo
    expect a (match Table.checkWord {} p c .w64 op thm with
        | .error e => e == s!"word: the theorem does not state {op.leanName .w64}'s equation"
        | .ok () => false)
      s!"checkWord refuses {s} with {t} ({what})"
  for (s, t, op, what) in wrongOp do
    let c ← need s
    let thm ← need t
    expect a (match Table.checkWord {} p c .w64 op thm with
        | .error e => e == s!"word: the theorem does not state {op.leanName .w64}'s equation"
        | .ok () => false)
      s!"checkWord refuses {what}"
  for (s, t, op) in accepted do
    let c ← need s
    let thm ← need t
    expect a (Table.checkWord {} p c .w64 op thm matches .ok ()) s!"checkWord accepts {s} with {t}"
    expect a (Table.checkWord {} p c .w32 op thm matches .error _) s!"checkWord refuses {s} at width 32"
    expect a (Table.checkWord { words := false } p c .w64 op thm matches .error _)
      s!"checkWord refuses {s} with words off"
  -- refused past the kernel, at the Src level, for the high word and for a carry component
  let push := fun (p : Program) (d : Decl) =>
    let c := p.size
    let ad := Builder.fakeAddr (c + 1000000)
    (p.push { ref := .member ad 0, addr := ad, decl := d }, c)
  for (op, subj, eqn) in [(WordOp.mulWideHi, loId, hiEqn), (.addCarryOut, addLoId, addLoEqn)] do
    let some ty := Table.statementWordEqnType p op subj | throw (IO.userError "no statement")
    let (p1, ax) := push p (.axio false 0 ty)
    let (p2, bad) := push p1 (Decl.thmOfTerm .safe 0 ty (.const ax []))
    expect a (Table.statementWordOp? p2 subj bad == some op) s!"the axiom's statement is {op.leanName .w64}'s"
    expect a (match Table.checkWord {} p2 subj .w64 op bad with
        | .error e => e.startsWith "theorem depends on a non-standard axiom"
        | .ok () => false)
      s!"{op.leanName .w64}'s statement for another function proved by a non-standard axiom is refused"
    let some subjTy := (Table.safeDefn? p subj).map (·.2.1) | throw (IO.userError "subject not safe")
    let (p3, fake) := push p (.axio false 0 subjTy)
    let some ty3 := Table.statementWordEqnType p3 op fake | throw (IO.userError "no statement")
    let (p4, ax4) := push p3 (.axio false 0 ty3)
    let (p5, thm5) := push p4 (Decl.thmOfTerm .safe 0 ty3 (.const ax4 []))
    expect a (match Table.checkWord {} p5 fake .w64 op thm5 with
        | .error e => e.startsWith "word: the subject of"
        | .ok () => false)
      s!"an axiom as the subject of {op.leanName .w64} is refused"
    let pb := { p with byStatement := p.byStatement.insert eqn }
    let s := if op == .mulWideHi then hiId else addLoId
    let op' := if op == .mulWideHi then WordOp.mulWideHi else .addCarryLo
    expect a (match Table.checkWord {} pb s .w64 op' eqn with
        | .error e => e.startsWith "word: the equation was read by its statement"
        | .ok () => false)
      s!"{op'.leanName .w64}'s theorem read by its statement is refused"
  -- meaning: F6w against the subjects' bodies, run by SrcEval in the program loaded without the
  -- subjects' entries
  let pOff := lOff.program
  let indexOff := Table.addrIndex pOff
  expect a ((List.range pOff.size).all fun c => match pOff.table.resolveOf c with
      | some (.word .w64 op _) => !statementOps.contains op
      | _ => true) "without the proposals, no such entry"
  let word := fun (q : Program) (n : Nat) => (q.mkWord? .w64 n).getD (.lit n)
  let mut cases := 0
  for x in bnd.filter (· < m) do
    for y in bnd.filter (· < m) do
      for (s, _, op) in accepted do
        let some cOff := (names[s]?).bind indexOff.get? | throw (IO.userError s!"{s} not read")
        let cs := if op.arity == 3 then carries else [0]
        for c in cs do
          cases := cases + 1
          let args := fun (q : Program) => if op.arity == 3 then [word q x, word q y, word q c]
            else [word q x, word q y]
          let rule := p.wordValue .w64 op (args p)
          let body := WordRules.deltaRun pOff 100000 cOff (args pOff)
          let code := if op == .mulWideHi then 0 else if op == .addCarryLo then 4
            else if op == .addCarryOut then 5 else if op == .subBorrowLo then 6 else 7
          let e := expected code x y c
          expect a (match rule, body with
              | .ok v, .ok v' => p.asWord? .w64 v == some e && pOff.asWord? .w64 v' == some e
              | _, _ => false)
            s!"F6w and the body of {s} agree on {x} {y} {c}: {outcome rule}, {outcome body}"
  -- runs of the root, with and without the entries, against the meanings
  let rootOf : Program → IO CId := fun q => match q.roots.head? with
    | some (_, c) => pure c
    | none => throw (IO.userError "no root")
  let rootId ← rootOf p
  let rootOff ← rootOf pOff
  for x in bnd do
    for y in bnd do
      for op in [0, 1, 4, 5, 6, 7, 8] do
        for c in (if op ≤ 1 then [0] else carries) do
          let rOn ← runRoot p 100000 rootId [op, x, y, c]
          let rOff ← runRoot pOff 100000 rootOff [op, x, y, c]
          let e := expected op x y c
          expectEq a (natOf rOn) (some e) s!"entry {op} {x} {y} {c}, with the entries"
          expectEq a (natOf rOff) (some e) s!"entry {op} {x} {y} {c}, without"
  -- a word result reads back at `nat` (`Readback.discover`), and only as a number
  match IxCC.Recheck.Readback.discover p default h32Id with
  | .ok (sig, ty) =>
    expect a (sig.inds.isEmpty && ty == .nat)
      "discover reads mulHi32's UInt32 result at nat with no inductive rows"
    let view := IxCC.Rt.Rc.Procs.Readback.treeView [] sig ty
    expect a ((view (.nat 7)).isSome) "a word result observed as a number is accepted"
    expect a ((view (.ctor 0 [.nat 7])).isNone)
      "a word result presented as a constructor cell is refused"
  | .error e => expect a false s!"discover refuses mulHi32's word result: {e}"
  -- a word field reads at `nat`: a constructor cell in its place is refused
  let wsig : IxCC.Rt.Sig := { inds := [[[.nat]]] }
  expect a ((IxCC.Rt.Rc.Procs.Readback.fieldsView [] wsig [.nat] [.nat 3]).isSome)
    "a word field observed as a number is accepted"
  expect a ((IxCC.Rt.Rc.Procs.Readback.fieldsView [] wsig [.nat] [.ctor 0 [.nat 3]]).isNone)
    "a word field presented as a constructor cell is refused"
  -- the grounding reads a word only at its pinned width
  match p.mkWord? .w32 5 with
  | some v =>
    expectEq a (p.asWord? .w32 v) (some 5) "a UInt32 tower reads as a word of width 32"
    expectEq a (p.asWord? .w64 v) none "a UInt32 tower is not a word of width 64"
    expectEq a (p.asWord? .w8 v) none "a UInt32 tower is not a word of width 8"
  | none => expect a false "the fixture pins the width-32 word tower"
  -- erasure emits the Lam word primitives
  match IxCC.Lam.erase p l.checked with
  | .ok (L, _) =>
    for op in statementOps do
      expect a ((WordRules.lamWords L).contains (.w64, op))
        s!"erasure emits {op.leanName .w64} as a Lam word primitive"
  | .error e => expect a false s!"erasure declines: {e.code}: {e.message}"
  return [s!"{accepted.length} entries by statement ({statementOps.length} operations); \
    {refused.length} near misses refused by the builder, {wrongOp.length} wrong operations by \
    checkWord; {cases} F6w cases against the bodies"]
where
  /-- Operations present in `fixtures/ixon-v4/src-statement-words` (codec round-trip above tests
  all of `Table.statementWordOps`). -/
  statementOps : List WordOp :=
    [.mulWideHi, .addCarryLo, .addCarryOut, .subBorrowLo, .subBorrowOut]

end IxCCTests.Src.StatementWords
