import IxCC.Src.Table.Word
import IxCCGrounding.WordForm

/-! Fences for the limb components a `word` entry names by statement (stage W-a,
`IxCC.Src.Table.statementWordOps`). Each is a 64-bit limb component of `WordOp`; each is binary,
the arity F6w reads (`Src.Program.wordValue`) and erasure's word case covers
(`Lam.Erase.Proof.word_value_sim`), so stage W-a adds no proof; and each has the grounding's
formula (`IxCCGrounding.spec`), so `WordFire` grounds its entries. A later stage that admits an
operation without one of these fails here. -/

#guard IxCC.Src.Table.statementWordOps.all (·.isLimb)

#guard IxCC.Src.Table.statementWordOps.all (·.arity == 2)

#guard IxCC.Src.Table.statementWordOps.all fun op => (IxCC.Grounding.spec .w64 op).isSome
