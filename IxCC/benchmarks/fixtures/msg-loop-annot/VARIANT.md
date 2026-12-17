# msg-loop-annot: annotated variant of `msg-loop`

**Source.** `../msg-loop/`, unchanged except for the annotations below; it computes
the same result, so `msg-loop/expected.txt` and the `msg-loop` twin apply.

**Change.** `import Ix.Compile.SourceContract.Elab` and `open scoped Ix.Modes`,
then ix definition assertions (`@[no_rc]`) and parameter/result modes
(`@[unique]`) on the definitions on the hot path; pattern-matching definitions
whose parameters carry a mode are rewritten from equation style to named binders
with a `match`. The source elaborates only inside this repository's Lake
workspace (the import is ix's), so it is frozen from the repository root
(`runner freeze --suite annotated`), and only `ixcc` rows can build it.

**Purpose.** The time and peak RSS of the `ixcc` rows on this source, beside the
same rows on `msg-loop`, measure what the written annotations buy.
