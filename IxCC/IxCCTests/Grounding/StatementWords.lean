import IxCCTests.Src.StatementWords
import IxCCGrounding.WordCheck
import IxCC.Shape.Src.Check

/-! # `tests-grounding`: the limb components named by statement, in both grounded checks

What the grounded verifier (`verifySoundShipped`, `Tier1 ∧ Tier2`) does with the `word` entries of
the limb components (`Src.Table.statementWordOps`, IxMP stages W-a and W-b), on the
`src-statement-words` fixture (`IxCCTests.Src.StatementWords`). Programs using them are accepted by
`verify-exe` under `CorrectToday`, relative to the source evaluator; in the grounded checks:

* **The word conjunct** (part `"word"` of the grounded check, `IxCCGrounding.WordCheck.wordB`)
  accepts each of them: an entry's stored theorem must state the grounding's formula. The binary
  `mulWideHi` has one (`spec`, two variables) and its statement passes `wordStmtB`; each ternary
  carry component has none there (`spec_arity_three`) but has a three-variable one (`spec3`,
  `IxCCGrounding.WordTernary`, added by IxMP lane R), and its statement passes `wordStmt3B`. `wordB`
  and `wordBOnly` hold on the entry's closure (the entry and its runtime references, the tower's
  constructors).
* **The Tier2 shape check** (`SrcShape.certOk`): a certificate listing a limb component's subject
  at its word shape is refused, because `entryOk` reads `wordOk` and the table of word operations
  (`wordArgs`) has no entry for any limb component, `mulWideHi` included. -/

namespace IxCCTests.Grounding.StatementWords

open IxCC IxCC.Grounding
open IxCC.Src (CId Width WordOp)
open IxCC.Shape (Shape)
open IxCCTests.Src (Assert expect)

def run : IO Bool := do
  let a : Assert ← IO.mkRef 0
  try
    let (l, _, names, _) ← IxCCTests.Src.StatementWords.loadAll
    let p := l.program
    let env := l.kernel.acc.env
    let κ : CId → KKey := fun c => (l.kernel.rd.key? c).getD Ix.Kernel.natName
    let lpsOf : CId → List Nat := fun c =>
      match env.find? (κ c) with
      | some ci => ci.toConstantVal.levelParams
      | none => []
    let index := Src.Table.addrIndex p
    let some tk := towKeys? p κ .w64 | throw (IO.userError "statement-words: no UInt64 tower keys")
    let mut lines : List String := []
    for (s, t, op) in IxCCTests.Src.StatementWords.accepted do
      let some c := (names[s]?).bind index.get? | throw (IO.userError s!"{s} not read")
      let some thm := (names[t]?).bind index.get? | throw (IO.userError s!"{t} not read")
      expect a (match p.table.resolveOf c with
          | some (.word w op' thm') => w == .w64 && op' == op && thm' == thm
          | _ => false) s!"{s} is a word entry"
      -- the word conjunct (`checkParts`' part "word", `wordB`), at the statement (`wordStmtB`)
      let stmt := wordStmtB env (κ c) (κ thm) .w64 op tk tk
      let stmt3 := wordStmt3B env (κ c) (κ thm) .w64 op tk tk
      let Sl := c :: ((p.runtimeRefs c).map (·.1)).filter (· != c)
      let word := wordB p env κ lpsOf Sl
      let wordOnly := wordBOnly p env κ lpsOf Sl
      let name := op.leanName .w64
      if op.arity == 2 then
        expect a ((spec .w64 op).isSome && stmt && !stmt3 && word && wordOnly)
          s!"grounding: {name} has a formula and {t} states it (wordStmtB {stmt}, wordB {word})"
      else
        expect a ((spec .w64 op).isNone && !stmt && (spec3 .w64 op).isSome && stmt3 && word &&
            wordOnly)
          s!"grounding: {name} has a three-variable formula and {t} states it (wordStmtB {stmt}, \
            wordStmt3B {stmt3}, wordB {word}, wordBOnly {wordOnly})"
      -- the Tier2 shape check: a certificate listing the subject at its word shape is refused
      let σ := IxCC.Shape.arrows (List.replicate op.arity (.word .w64)) (.word .w64)
      let cert : SrcShape.Cert := { insts := [(c, [], σ)], enums := [], datas := [] }
      expect a ((SrcShape.wordArgs .w64 op).isNone && !SrcShape.entryOk p cert c [] σ &&
          !SrcShape.certOk p cert)
        s!"Tier2 shape: {name} must be outside the fragment (wordArgs none, entryOk and certOk false)"
      lines := lines ++ [s!"{s} ({name}): Tier2 certOk false: entryOk refuses the instance \
        ({op.arity} words → word), `wordArgs .w64 {name}` is none"]
    for line in lines do
      IO.println s!"statement words, refused: {line}"
    -- fail-closed: a carry component's theorem offered for another operation (another formula, or
    -- the binary `mulWideHi`) does not pass `wordStmt3B`
    for (s, t, op) in IxCCTests.Src.StatementWords.accepted do
      let some c := (names[s]?).bind index.get? | throw (IO.userError s!"{s} not read")
      let some thm := (names[t]?).bind index.get? | throw (IO.userError s!"{t} not read")
      for op' in [WordOp.mulWideHi, .addCarryLo, .addCarryOut, .subBorrowLo, .subBorrowOut] do
        if op' != op then
          expect a (!wordStmt3B env (κ c) (κ thm) .w64 op' tk tk)
            s!"grounding: {t} must not pass wordStmt3B as {op'.leanName .w64}"
    IO.println s!"tests-grounding (statement words): {← a.get} assertions passed"
    return true
  catch error =>
    IO.eprintln s!"FAIL: grounding (statement words): {error}"
    return false

end IxCCTests.Grounding.StatementWords
