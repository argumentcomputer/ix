import IxCK.Resource.Statement
import IxCK.Resource.Check

/-!
# IxCK Main Theorems — Resource Mode Checker Soundness (`IxCK.Resource`)

IxCK's resource-mode model (`IxCK/Resource/`) checks Ixon v5 ownership,
borrowing, locality, once-closure, and erasure annotations against a reference
evaluator (`runR`) equipped with four runtime violation monitors.

## Key definitions to jump to
* `IxCK.Resource.check` — the mode checker (`IxCK/Resource/Check.lean`)
* `IxCK.Resource.CheckSound` — end-to-end checker soundness predicate (`IxCK/Resource/Check.lean`)
* `IxCK.Resource.ModeSafe` — mode safety over all seeds, inputs, and externs (`IxCK/Resource/Statement.lean`)
* `IxCK.Resource.DefaultOk` & `ReadsRespectErasure` (`IxCK/Resource/Statement.lean`)
* `IxCK.Resource.runR` — monitored reference evaluator (`IxCK/Resource/Eval.lean`)
* `IxCK.Resource.Reads` — reading Ixon records into a run program (`IxCK/Resource/Read.lean`)

Original proof files in `ix`:
* `IxCK/Resource/Proof/{DefaultOk,F5,CheckSound}.lean`
* `IxCK/Resource/Audit.lean`
-/

namespace IxCK.Resource.Proof

open IxCK.Resource

/-- **Fast-path soundness (`DefaultOk`)**: a run program whose modes are all
default never triggers any of the four mode violations in `runR`.
(Source: `IxCK/Resource/Proof/DefaultOk.lean`) -/
theorem defaultOk : DefaultOk :=
  sorry

/-- **Supplied run behaviours respect erasure (`ReadsRespectErasure`)**: for
any program read by `Reads`, no supplied behaviour (case rule, primitive,
constructor, or extern) reads an interface-erased position.
(Source: `IxCK/Resource/Proof/F5.lean`) -/
theorem readsRespectErasure : ReadsRespectErasure :=
  sorry

/-- **End-to-end mode-checker soundness (`CheckSound`)**: whenever
`IxCK.Resource.check` accepts a subject `s` over an environment `env`, `s` is
`ModeSafe` at the checker's oracle limits (no erased read, no use-after-unique-
transfer, no escaping borrow, no double call of a once-closure).
(Source: `IxCK/Resource/Proof/CheckSound.lean`) -/
theorem checkSound (KernelRead : Ix.Kernel.Env .anon → Subject → Prop) :
    CheckSound KernelRead :=
  sorry

end IxCK.Resource.Proof
