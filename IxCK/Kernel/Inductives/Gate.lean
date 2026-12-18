module

public import IxCK.Kernel.Inductives.Gate.Syntax
public import IxCK.Kernel.Inductives.Gate.Uniform
public import IxCK.Kernel.Inductives.Gate.Params
public import IxCK.Kernel.Inductives.Gate.RawRec
public import IxCK.Kernel.Inductives.Gate.Elim
public import IxCK.Kernel.Inductives.Gate.Nested
public import IxCK.Kernel.Inductives.Gate.Pins
public import IxCK.Kernel.Inductives.Gate.RecEq
public import IxCK.Kernel.Inductives.Gate.MemberFree

/-!
# Gate G: the inductive installer accepts no block Lean v4.34.1 rejects

Each check mirrors a named piece of Lean's `add_inductive` (`src/kernel/inductive.cpp` at
the `v4.34.1` tag). Each is a pure, total function over IxCK's kernel terms and the block's
record fields, returning a `Verdict`; the installer refuses the block on the first verdict
that is not `ok` (a `reject` is Lean's reject, a `decline` an unsupported case).

In the order an installer can run them, with what each needs:

| check | module | runs | needs |
|---|---|---|---|
| G2, uniform occurrences | `Uniform` | first, on the record's declared constructor types | member keys, level count, `nP` |
| parameters read syntactically | `Params` | before the former stage | first member's declared type, constructor types |
| G3, Lean's auxiliary list | `Nested` (`auxClasses`) | after the formers are installed | member constructor types, the environment's inductive types, the input's motive count and one recursor type |
| G7, one recursor per class | `Nested` (`oneRecPerClass`) | with G3 | G3's list, the recursor types, `nP + motives + minors` |
| G5, elimination level | `Elim` (`elimLevel`) | after the constructor stage | first member's result level and first constructor's field sorts (inferred), member and auxiliary counts |
| K flag | `Elim` (`kTarget`) | with G5 | as G5 |
| G1, record fields | `Pins` (`recordPins`) | after G3 and G5 | the records' counts and flags, Lean's index counts (members and auxiliary types), G3, G5, K |
| G4, recursive-field targets | `Nested` (`auxRewrite`, `validIndApp`) | in the recursor generator, per recursive field | the constructor rewritten by `auxRewrite` with the installer's auxiliary keys, the end of each field's `whnf` telescope in it, index counts |
| eta and unit-likeness | `RawRec` | when the capabilities are set | member keys, declared constructor types, constructor and index counts |
| member-freeness | `MemberFree` | after the positivity walk | the walked normal forms |
| G6, stored recursors against the generated ones | not a module here: `checkStoredRecs` in the installer's tail (`BlockTail.lean`), with `leanRecEq` at a member major and `eqUpToLevels` at an auxiliary recursor's | after generation | the stored and generated recursor types and rules |
-/
