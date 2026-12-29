import IxDE.Git.Plumbing
import IxDE.Git.B2M16Stream
import IxDE.Git.ObjectStore
import IxDE.Git.OrphanRefs
import IxDE.Git.Proof

/-!
# `IxDE.Git` — 100% Pure Lean Git Bridge (Option B Replacement for `crates/ixde-git`, ZERO JSON)

Umbrella barrel module re-exporting:
- `IxDE.Git.Plumbing`: Direct-`argv` binary-safe real-`git` plumbing (`init`, `hash-object`,
  `mktree`, `commit-tree`, `update-ref --stdin` atomic CAS, `cat-file` (`--batch`, `-t`, `-s`),
  `ls-tree`, `for-each-ref`, `rev-parse`, `fsck --full --strict`, `.gitattributes`).
- `IxDE.Git.B2M16Stream`: Pure Lean streaming `16 KiB` `B2M16` + `E9 08` outboard codec &
  `O(log N)`-stack chunk-by-chunk verifier built directly on `Ix.Address.B2M16`.
- `IxDE.Git.ObjectStore`: Class-Based 3B Git-Diet (`anchored` | `all` | `none`, closing `P2-12`),
  exact `152 B` `E9 03` `IXPT v1.0` binary pointer codec, `LocalV10Hydrator` (`IxStore v10`),
  and `2+2+124` sharded `refs/ix/store/v1.0/objects` CAS with fail-closed `cat-file -s` & `B2M16` verification.
- `IxDE.Git.OrphanRefs`: Atomic CAS orphan/headless refs (`refs/ixde/wiki`, `refs/ixde/issues`,
  `refs/ixde/agents/<id>`, `refs/ixde/ns`, `refs/ixde/op-log`) directly reusing Lean's canonical
  `IxDE.{Store,Wiki,Issues,AgentM,IxNS}` codecs (ZERO duplicated wire codecs!).
- `IxDE.Git.Proof`: Kernel-checked soundness theorems, `#guard_module_axioms_under IxDE.Git`,
  `#guard_msgs in #print axioms`, and compile-time Zero-JSON import fence.
-/
