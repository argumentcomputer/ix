import IxCC.Src.Table.Word
import IxCC.Lam.Erase.Proof.Word
import IxCCGrounding.WordFire

/-! Fences for the limb components a `word` entry names by statement (stages W-a and W-b,
`IxCC.Src.Table.statementWordOps`). Each is a 64-bit limb component of `WordOp`; each is binary or
ternary, the arities F6w reads (`Src.Program.wordValue`) and erasure's word case covers
(`Lam.Erase.Proof.word_value_sim`); the binary one (`mulWideHi`) has the grounding's formula
(`IxCCGrounding.spec`), so `WordFire` grounds its entries; the ternary ones have none there
(`IxCC.Grounding.spec_arity_three`) but have the three-variable one (`IxCC.Grounding.spec3`, added
by IxMP lane R), so `WordFire` grounds their entries too (`WordStmt3`). A later stage that admits an
operation outside these classes fails here. -/

#guard IxCC.Src.Table.statementWordOps.all (·.isLimb)

#guard IxCC.Src.Table.statementWordOps.all fun op => op.arity == 2 || op.arity == 3

#guard IxCC.Src.Table.statementWordOps.all fun op =>
  (IxCC.Grounding.spec .w64 op).isSome == (op.arity == 2)

#guard IxCC.Src.Table.statementWordOps.all fun op =>
  (IxCC.Grounding.spec3 .w64 op).isSome == (op.arity == 3)

/-! Axiom fences for the lemmas stage W-b adds. -/

/-- info: 'IxCC.Lam.Erase.Proof.eval3_word' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Lam.Erase.Proof.eval3_word

/-- info: 'IxCC.Lam.Erase.Proof.wordResult_word_sim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Lam.Erase.Proof.wordResult_word_sim

/-- info: 'IxCC.Lam.Erase.Proof.primResult_word3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Lam.Erase.Proof.primResult_word3

/-- info: 'IxCC.Grounding.spec_arity_three' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Grounding.spec_arity_three
