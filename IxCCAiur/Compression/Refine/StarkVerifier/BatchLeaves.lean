import IxCCAiur.Compression.Refine.StarkVerifier.BatchRep
import IxCCAiur.Compression.CompressWrapPure
import Ix.Cert.MultiStarkSource.Obs.Names

/-! # The callees of `StarkVerifier::verify_batch` (`Refine.StarkVerifier.BatchLeaves`)

`StarkVerifier::verify_batch` refines `CompressWrapPure.verifyBatchWithFloor 1` through the
refinement lemmas of its callees. This file states those lemmas as propositions (`…Leaf`), in
the uniform shape of the refinement template: a recorded derivation (`ObsFn`) of the callee on
arguments representing mirror values, with the execution bound on its calls, yields an extension
of the heap, the acceptance of the mirror where the mirror can reject, and a result representing
the mirror's result.

A deployed check whose caller asserts that it returns `1` is stated against a `0`/`1` mirror
function: a derivation returning `1` makes the mirror function `1`. Where the mirror inlines the check into `verifyBatchWithFloor`, the function
is a small helper here (`shardCountOk`, `batchBoundsOk`, `closureWidthsOk`).

The shard verifier's leaf and the bundle of all leaves are in `BatchShardLeaf.lean`. -/

set_option autoImplicit false

namespace Refine.StarkVerifier

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure
open MultiStark (F)
open Refine.ProofDes (headersL proofsL messagesL roundL extssL extsL countBound)

/-- The source world of every lemma. -/
abbrev W : World F := MultiStarkSource.Aggregate.W

/-- The execution bound on recorded calls. -/
abbrev Bounded (cs : List (Call F)) : Prop := FieldArgsBounded cs callBound

/-! ## Mirror checks the mirror inlines -/

/-- The shard count `n` is in `1 ..= 2^16` (`StarkVerifier::assert_shard_count_ok`). -/
def shardCountOk (n : Nat) : Nat := if n == 0 || n > 65536 then 0 else 1

/-- The lookup counts of the key, `S7-02` call-pull lane cap, and the row bounds of the headers
(`StarkVerifier::assert_batch_bounds`). -/
def batchBoundsOk (S : SysKey) (H : ShardHeaderList) : Nat :=
  if lookupsCountOk S.circuits == 0 then 0
  else if circuitCallPullsOk S.circuits == 0 then 0
  else batchRowsOk (circuitRowWeights S.circuits) H 0

/-- Every closure pull names a ROM width of the key, and there are at most
`#shards · #widths` pulls (`StarkVerifier::assert_closure_widths_ok`). -/
def closureWidthsOk (C : SysCircuitList) (H : ShardHeaderList) (M : BatchMessageList) : Nat :=
  let rw := systemRomWidths C
  let cw := assertClosureWidthsLoop M rw 0
  if cw.fst == 0 || cw.snd > shardHeaderListLen H * natListLen rw then 0 else 1

/-! ## The key's bounds

The well-formedness of a key that `readSystem` accepts (`sysOk_of_readSystem`, `BatchSysOk.lean`):
parameters, widths and counts are `u16` limbs, the pinning flag is `0` or `1`, there are fewer
than `2^16` circuits, one fixed-trace index per circuit, fewer than `2^16` lookups per circuit
and arguments per lookup. -/

/-- Every child/column index stored inside a decoded `SysNode` fits in `u16`. -/
def NodeDagOk : SysNode → Prop
  | .const _ => True
  | .pub i => i < 2 ^ 16
  | .isFirstRow | .isLastRow | .isTransition => True
  | .add a b | .sub a b | .mul a b => a < 2 ^ 16 ∧ b < 2 ^ 16
  | .neg a => a < 2 ^ 16
  | .var _ _ c => c < 2 ^ 16

/-- Well-formedness of a decoded circuit's DAG node count, node indices, zero indices, and
lookup indices: all counts, node IDs, and column indices fit in `u16` (`< 2^16`), and the node
list length matches `c.nodeCount`. -/
def CircuitDagOk (c : SysCircuit) : Prop :=
  c.nodeCount < 2 ^ 16 ∧
  (sysNodesL c.nodes).length = c.nodeCount ∧
  (∀ nd ∈ sysNodesL c.nodes, NodeDagOk nd) ∧
  c.zeros.toL.length < 2 ^ 16 ∧
  (∀ z ∈ c.zeros.toL, z < 2 ^ 16) ∧
  (∀ lk ∈ lookupsL c.lookups, lk.multNode < 2 ^ 16 ∧ ∀ a ∈ lk.args.toL, a < 2 ^ 16)

/-- The bounds of a decoded verifying key. -/
def SysOk (S : SysKey) : Prop :=
  S.params.logBlowup < 2 ^ 16 ∧ S.params.capHeight < 2 ^ 16 ∧
    S.params.logFinalPolyLen < 2 ^ 16 ∧ S.params.maxLogArity < 2 ^ 16 ∧
    S.params.numQueries < 2 ^ 16 ∧ S.params.commitPowBits < 2 ^ 16 ∧
    S.params.queryPowBits < 2 ^ 16 ∧ S.params.pinning < 2 ∧
    (circuitsL S.circuits).length < 2 ^ 16 ∧
    (optIdxsL S.prepIndices).length = (circuitsL S.circuits).length ∧
    (∀ c ∈ circuitsL S.circuits, c.mainWidth < 2 ^ 16 ∧ c.prepWidth < 2 ^ 16) ∧
    (∀ c ∈ circuitsL S.circuits, (lookupsL c.lookups).length < 2 ^ 16) ∧
    (∀ c ∈ circuitsL S.circuits, ∀ lk ∈ lookupsL c.lookups, lk.args.toL.length < 2 ^ 16) ∧
    ∀ c ∈ circuitsL S.circuits, CircuitDagOk c

theorem SysOk.pinning_lt {S : SysKey} (h : SysOk S) : S.params.pinning < 2 := h.2.2.2.2.2.2.2.1

theorem SysOk.widths {S : SysKey} (h : SysOk S) :
    ∀ c ∈ circuitsL S.circuits, c.mainWidth < 2 ^ 16 ∧ c.prepWidth < 2 ^ 16 :=
  h.2.2.2.2.2.2.2.2.2.2.1

/-- Every circuit has fewer than `2^16` lookups. -/
theorem SysOk.lookupCounts {S : SysKey} (h : SysOk S) :
    ∀ c ∈ circuitsL S.circuits, (lookupsL c.lookups).length < 2 ^ 16 :=
  h.2.2.2.2.2.2.2.2.2.2.2.1

/-- Every lookup has fewer than `2^16` arguments. -/
theorem SysOk.lookupArgCounts {S : SysKey} (h : SysOk S) :
    ∀ c ∈ circuitsL S.circuits, ∀ lk ∈ lookupsL c.lookups, lk.args.toL.length < 2 ^ 16 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Every circuit's DAG node count, node indices, zeros, and lookup indices fit in `u16`. -/
theorem SysOk.dagOk {S : SysKey} (h : SysOk S) :
    ∀ c ∈ circuitsL S.circuits, CircuitDagOk c :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2

/-! ## Library leaves -/

/-- `Lists::length` at the instance `fname` of the node enum `ename`: the length as a field
element, heap unchanged. -/
def LengthLeaf (fname ename : String) : Prop :=
  ∀ {α : Type} (R : Heap F → α → SourceValue F → Prop) {xs : List α} {v r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)},
    Aiur.Library.List.RepList ename R h xs v → ObsFn W fname [v] h r h' cs →
    h' = h ∧ r = .field (xs.length : F)

/-- `Lists::concat` at the instance `fname` of the node enum `ename`: a list holding the
concatenation, in an extension of the heap. -/
def ConcatLeaf (fname ename : String) : Prop :=
  ∀ {α : Type} (R : Heap F → α → SourceValue F → Prop), HeapMono₂ R →
    ∀ {xs ys : List α} {xv yv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    Aiur.Library.List.RepList ename R h xs xv → Aiur.Library.List.RepList ename R h ys yv →
    ObsFn W fname [xv, yv] h r h' cs →
    Heap.Extends h h' ∧ Aiur.Library.List.RepList ename R h' (xs ++ ys) r

/-! ## Extension arithmetic -/

/-- `Pcs::eg3_add` is `extAdd` on canonical elements. -/
def Eg3AddLeaf : Prop :=
  ∀ {a b : ExtGl} {av bv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    RepExt h a av → RepExt h b bv → ObsFn W "Pcs::eg3_add" [av, bv] h r h' cs →
    Heap.Extends h h' ∧ RepExt h' (extAdd a b) r

/-- `StarkVerifier::ext_is_zero` is `extIsZero` on canonical elements. -/
def ExtIsZeroLeaf : Prop :=
  ∀ {e : ExtGl} {v r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    RepExt h e v → ObsFn W "StarkVerifier::ext_is_zero" [v] h r h' cs →
    Heap.Extends h h' ∧ r = natV (extIsZero e)

/-! ## Batch checks -/

/-- `StarkVerifier::assert_shard_count_ok(k)`. -/
def ShardCountLeaf : Prop :=
  ∀ {x : F} {r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    ObsFn W "StarkVerifier::assert_shard_count_ok" [.field x] h r h' cs → Bounded cs →
    Heap.Extends h h' ∧ (r = .field 1 → shardCountOk x.val = 1)

/-- `StarkVerifier::assert_batch_bounds(sys, headers)`. -/
def BatchBoundsLeaf : Prop :=
  ∀ {S : SysKey} {H : ShardHeaderList} {sv hv r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)},
    RepSys h S sv → SysOk S → RepHeaders h H hv → ProofDes.ShardHeaderListWf countBound H →
    ObsFn W "StarkVerifier::assert_batch_bounds" [sv, hv] h r h' cs → Bounded cs →
    Heap.Extends h h' ∧ (r = .field 1 → batchBoundsOk S H = 1)

/-- `StarkVerifier::assert_row_budget(sys, headers)` (binary `L = 5` budget, matching
`rowBudgetOkWithFloor 0`; combined with `logBlowup = 2` from shard 0, yields `rowBudgetOk`). -/
def RowBudgetLeaf : Prop :=
  ∀ {S : SysKey} {H : ShardHeaderList} {sv hv r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)},
    RepSys h S sv → SysOk S → RepHeaders h H hv → ProofDes.ShardHeaderListWf countBound H →
    batchBoundsOk S H = 1 →
    ObsFn W "StarkVerifier::assert_row_budget" [sv, hv] h r h' cs → Bounded cs →
    Heap.Extends h h' ∧ (r = .field 1 → rowBudgetOkWithFloor 0 S H = 1)

/-- `StarkVerifier::assert_closure_pairs(messages, 0, 0)`. -/
def ClosurePairsLeaf : Prop :=
  ∀ {M : BatchMessageList} {mv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    RepMessages h M mv → ProofDes.BatchMessageListWf countBound M →
    ObsFn W "StarkVerifier::assert_closure_pairs" [mv, .field 0, .field 0] h r h' cs →
    Bounded cs →
    Heap.Extends h h' ∧ (r = .field 1 → assertClosurePairs M u64Zero u64Zero 0 = 1)

/-- `StarkVerifier::assert_closure_widths_ok(circuits, headers, messages)`. -/
def ClosureWidthsLeaf : Prop :=
  ∀ {S : SysKey} {H : ShardHeaderList} {M : BatchMessageList} {cv hv mv r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)},
    RepSysCircuits h S.circuits cv → SysOk S → RepHeaders h H hv →
    ProofDes.ShardHeaderListWf countBound H → RepMessages h M mv →
    ProofDes.BatchMessageListWf countBound M →
    ObsFn W "StarkVerifier::assert_closure_widths_ok" [cv, hv, mv] h r h' cs → Bounded cs →
    Heap.Extends h h' ∧ (r = .field 1 → closureWidthsOk S.circuits H M = 1)

/-- `StarkVerifier::messages_acc(acc, messages, β, γ)`. -/
def MessagesAccLeaf : Prop :=
  ∀ {acc lch fch : ExtGl} {M : BatchMessageList} {av mv lv fv r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)},
    RepExt h acc av → RepMessages h M mv → ProofDes.BatchMessageListWf countBound M →
    RepExt h lch lv → RepExt h fch fv →
    ObsFn W "StarkVerifier::messages_acc" [av, mv, lv, fv] h r h' cs → Bounded cs →
    Heap.Extends h h' ∧ (messagesAcc acc M lch fch).ok = 1 ∧
      RepExt h' (messagesAcc acc M lch fch).lastAcc r

/-! ## Batch transcript -/

/-- `Transcript::batch_fiat_shamir(tlimbs, prep_cap, headers, messages)` (no pinning): when the
mirror's challenger samples succeed (the deployed challenger has no rejection bound, the mirror's
gives up after 64 consecutive rejections), the result is the mirror's `(β, γ, input)`. -/
def BatchFsLeaf : Prop :=
  ∀ {tl : U64List} {cap : DigestBytesList} {H : ShardHeaderList} {M : BatchMessageList}
    {tv cv hv mv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    RepU64List h tl tv → RepDigestList h cap cv → RepHeaders h H hv →
    ProofDes.ShardHeaderListWf countBound H → RepMessages h M mv →
    ProofDes.BatchMessageListWf countBound M → (batchFiatShamir tl cap H M).ok = 1 →
    ObsFn W "Transcript::batch_fiat_shamir" [tv, cv, hv, mv] h r h' cs → Bounded cs →
    Heap.Extends h h' ∧
      ∃ lv fv iv, r = .tuple [lv, fv, iv] ∧ RepExt h' (batchFiatShamir tl cap H M).lch lv ∧
        RepExt h' (batchFiatShamir tl cap H M).fch fv ∧
        RepBytes h' (batchFiatShamir tl cap H M).input iv

/-- `Transcript::pinned_fiat_shamir(tlimbs, prep_cap, headers, messages, pinned)`: when the
mirror's challenger samples succeed, the result is the mirror's `(z₀, β, γ, input)`. -/
def PinnedFsLeaf : Prop :=
  ∀ {tl : U64List} {cap : DigestBytesList} {H : ShardHeaderList} {M : BatchMessageList}
    {P : OpenedRound} {tv cv hv mv pv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    RepU64List h tl tv → RepDigestList h cap cv → RepHeaders h H hv →
    ProofDes.ShardHeaderListWf countBound H → RepMessages h M mv →
    ProofDes.BatchMessageListWf countBound M → RepRound h P pv →
    ProofDes.OpenedRoundWf countBound P → (pinnedFiatShamir tl cap H M P).ok = 1 →
    ObsFn W "Transcript::pinned_fiat_shamir" [tv, cv, hv, mv, pv] h r h' cs → Bounded cs →
    Heap.Extends h h' ∧
      ∃ zv lv fv iv, r = .tuple [zv, lv, fv, iv] ∧
        RepExt h' (pinnedFiatShamir tl cap H M P).z0 zv ∧
        RepExt h' (pinnedFiatShamir tl cap H M P).lch lv ∧
        RepExt h' (pinnedFiatShamir tl cap H M P).fch fv ∧
        RepBytes h' (pinnedFiatShamir tl cap H M P).input iv

end Refine.StarkVerifier
