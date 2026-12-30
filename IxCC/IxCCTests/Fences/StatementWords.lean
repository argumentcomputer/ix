import IxCC.Src.Table.Word
import IxCC.Lam.Erase.Proof.Word
import IxCC.Ground.WordCheck

/-! Fences for the limb components a `word` entry names by statement (stages W-a, W-b, and W2-H.2,
`IxCC.Src.Table.statementWordOps`). Each is a 64-bit limb component of `WordOp`; each has source
arity in `{1, 2, 3, 4}` (`clz64`: 1, `mulWideHi`: 2, carry components: 3, `divWideQ`/`divWideR`: 4);
the binary one has `IxCC.Grounding.spec`; the ternary carry ones have `IxCC.Grounding.spec3`; and
`clz64`, `divWideQ`, `divWideR` are grounded via `WordStmtClz` and `WordStmtDivWide` (their
grounding axiom fences live in `IxCCGrounding/Fence.lean`). -/

#guard IxCC.Src.Table.statementWordOps.all (·.isLimb)

#guard IxCC.Src.Table.statementWordOps.all fun op =>
  op.srcArity .w64 == 1 || op.srcArity .w64 == 2 || op.srcArity .w64 == 3 || op.srcArity .w64 == 4

#guard IxCC.Src.Table.statementWordOps.all fun op =>
  (IxCC.Grounding.spec .w64 op).isSome == (op.arity == 2)

#guard IxCC.Src.Table.statementWordOps.all fun op =>
  (IxCC.Grounding.spec3 .w64 op).isSome == (op.arity == 3 && !op.isDivWide)

#guard IxCC.Src.Table.statementWordOps.contains .clz64
#guard IxCC.Src.Table.statementWordOps.contains .divWideQ
#guard IxCC.Src.Table.statementWordOps.contains .divWideR

/-! Axiom fences for stages W-b and W2-H.2. -/

/-- info: 'IxCC.Lam.Erase.Proof.eval3_word' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.Lam.Erase.Proof.eval3_word

/-- info: 'IxCC.Lam.Erase.Proof.wordResult_word_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Lam.Erase.Proof.wordResult_word_sim

/-- info: 'IxCC.Lam.Erase.Proof.primResult_word3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Lam.Erase.Proof.primResult_word3
