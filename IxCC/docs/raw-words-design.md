# Raw 64-bit words in data on the reference-counted route

Lane L5 of the EP1 swarm (2026-11-30). Plan item P2 / decision D4 / lane B item B4 /
lane A item W6; the remainder of `rc-raw-words` (DR2 stage W2) after slice VS0.
Paths are relative to `IxCC/IxCC/` unless they start with another directory.

## 1. Where VS0 left it

A register of a function is *raw* when it holds the untagged word `n` of a `UInt64`
(`n < 2^64`) instead of the tagged immediate `2n + 1`, which exists only below `2^63`.
The layout is `Cfg.Rc.RawLayout` (`vars`: raw registers per function, `rets`: functions
with a raw result) on the RC candidate (`Cfg.Rc.Program.raw`). It is untrusted: the
producer (`Cfg/Rc/Raw.lean`, `infer`) proposes the 64-bit positions of the checked shape
certificate and demotes until the flow check `Raw.rawOk` holds, and `Native.lower` checks
`rawOk` on the consumed program. The lowering reads the layout through
`Rt.Lower.Tables.rawVar`/`rawParams`/`rawRet` (`operandAt`: a raw position takes a
register as is and a literal below `2^64` as its untagged word; anything else fails with
`natOverflow`).

`rawOk` today (`Cfg/Rc/Raw.lean`):

| Rule | Where it bites |
| --- | --- |
| every flow (copy, call argument, edge argument, return, tail call, call destination) joins positions of equal flags (`argFits`, `instrOk`, `termOk`) | a word that reaches a tagged position is demoted to tagged |
| a function with a raw register or result holds only `rawFnInstr`: 64-bit word operations on the raw path, copies into raw registers, the `Nat` successor's projection, program calls (`rawFree`) | no heap construct, no `inc`/`dec` marker, **no tagged primitive and no tagged copy** in such a function |
| `L.rets.isEmpty` | no function returns a raw word |
| exported functions have no raw parameter and no raw result (`exportOk`) | the root ABI stays tagged |

Raw *parameters* across calls are already admitted (the seed proposes them, `instrOk` checks
call arguments against `paramsOf`, `termOk` checks tail calls) and proved
(`Bridge.RawSlots.slot_operands_words`, `slots_bindParams`, `consumed_user_call_entry`).

So a `UInt64` at or above `2^63` fails with `natOverflow` as soon as it is returned, stored
in a constructor field, list or array, or computed in a function that allocates or does
`Nat` arithmetic. About half of all Goldilocks elements are such words.

## 2. Representation (target)

The layout is a function of the checked shape certificate (`Fir.Shape.ShapeCert`,
`Shape.slot`), as in ONE-PIPELINE section 2.4, kept as the `Cfg.Rc` annotation VS0
introduced (decision: no `Fir.Rep` certificate on this route; see step S5):

| Position | Raw when | Native form |
| --- | --- | --- |
| register, parameter, join parameter | its shape's slot is `raw w64` and every flow into or out of it is raw | untagged word |
| function result | the result shape's slot is `raw w64`, every `ret` and tail call agrees, the function is not exported | untagged word in the return register |
| constructor field (S3) | every table entry listing the constructor key gives the field a `raw w64` shape | scalar-tail word: the cell is `nobj` scanned fields then `nscalar` raw words (`Rt.Rc.CellLayout`); field `i` lives at `scalarSlot c i` |
| uniform position (generic field, `List`/`Option`/`Except` payload, tagged parameter) holding a word (S4) | never raw | below `2^63` a tagged immediate; at or above, the address of a one-word leaf cell `⟨nobj = 0, nscalar = 1, tag = 0⟩` (`Fir.Rep.wordBoxCtor`) |
| array element | lane `rc-arrays`/B3 (packed kinds) | not this lane |

The abstract models do not change. `Own` and `Cfg` values of a word stay `Nat` literals
below `2^64`; the representation lives only in the physical relation (Cfg ↔ Lir). Hence
the ownership theorems (`checkOwned_refines`, `checkOwned_reclaims`) are untouched by S1–S3 (Own never sees layouts), and every
public theorem above `Cfg.Rc.Native` keeps its statement (internal root lemmas gain one
hypothesis, section 4).

## 3. Invariants

### 3.1 Registers (VS0, kept)

`FrameState` (`Proof/Native/FrameState.lean`) holds, per activation:

- `words : FusedWords addresses (Omit T fn fd) bound source.env target.env`: the tagged relation
  `valueWord` on every register except the omitted ones (fused comparisons, raw registers);
- `raws : RawWords (T.rawVar fn) source.env target.env`: a raw register holds `RawVal v w`
  (`v = .lit (.nat n)`, `n < 2^64`, `w = UInt64.ofNat n`).

`SlotVal addresses r v w` (`Bridge/RawSlots.lean`) is the value's word at a position of flag
`r`; `SlotsRel` lifts it to argument lists.

### 3.2 Results (S1)

`Returned` and `ResultAt` (`Proof/Native/Outcome.lean`) take a flag `rawRet : Bool`
(default `false`): the raw-result flag of the function whose code is running.
`Returned.represented : SlotVal addresses rawRet value word`. `PhysicalAtClock` and
`PhysicalCode` instantiate it with `P.raw.retRaw source.fn`. Threading:

| Construct | Obligation |
| --- | --- |
| `ret a` | `operandAt f (rawRet f) a` gives the word at the flag (`slot_operand_word`, with `termOk`'s `argFits`) |
| `x := g(args)` | `instrOk` gives `isRaw f x = retRaw g`; the callee's `ResultAt … (retRaw g)` supplies `SlotVal … (retRaw g)`; resume binds `x` by `RawWords.insert_raw`/`FusedWords.bind_raw` when raw, by `bind`/`insert_tagged` when tagged |
| `tcall g args` | `termOk` gives `retRaw g = retRaw f`, so the callee's result relation is the caller's |
| jumps, cases, every instruction | the flag is the running function's, unchanged; generic lemmas (`prefix`, `charge`, `weaken`, `of_fails`) are polymorphic in it |
| entry / roots | the root's result is tagged: `exportOk` for exported roots; the internal root theorems take `rawRet root = false` beside the existing tagged-parameter hypothesis `entry` |

### 3.3 Heap constructs in functions with raw registers (S2)

Today every heap-construct proof first drops to the fused relation (`FrameState.fused`,
`ofFused`), which needs `∀ y, rawVar fn y = false`; and `instr_sim`/`RhsSim`
(`Rt/Proof/Ops.lean`) conclude only `EnvRel` for the new environment, so nothing says what
happened to a raw register. The invariant to add is a **frame condition**:

    RhsSim … ∧ ∀ y < sup, y ≠ x → ρl'[y]? = ρl[y]?

true of every lowered instruction (it writes `x` and fresh temporaries `≥ st.fresh ≥ sup`),
and the same for the wrapper calls (`alloc`, `dec`, `reset`/`reuse` wrappers push a frame and
return into `x` only). With it, `RawWords` is carried by `agree`, `temp` and `insert_tagged`
(destinations of heap constructs are tagged by `instrOk`), and each heap proof is stated over
`Omit` instead of `Fused`; most bridge lemmas are already generic in the omitted predicate `D`.
The memory side needs nothing: raw registers are not memory.

A cheaper alternative to evaluate first: make the tagged relation flag-aware instead of adding a
frame conjunct. `Rt.Proof.EnvRel.val` (and the RC route's `FusedWords.word`) would relate a raw
register by `RawVal` (which does not depend on the heap prefix `P` or the address map, so
`mono`, `placeFresh` and the history lemmas keep it for free) and a tagged one as today; every
simulation already ends in `EnvRel.insert` for its tagged destination, which would then carry
the raw registers with no change to the individual proofs. The cost moves into `insert`,
`agree` and the operand lemmas (`operand_rel` must refuse a raw register at a tagged
position, which `argFits` gives). Measure both on `Rt/Proof/Ops*.lean` before choosing.

### 3.4 Cells with scalar words (S3)

`Rt.Rc.Procs.LiveCell` requires `nscalar = 0` and relates every field by `valueWord`. The
generalised cell relation reads the constructor's layout: scanned field `i` at offset
`8 (1 + slot i)` by `valueWord`, scalar field at `8 (1 + nobj + j)` by `RawVal`. Release
scans only `nobj` fields (the runtime already recycles a scalar-only cell at once,
`Rt.Rc.Gen.dec` block 11), so scalars are never read as pointers. `HeapCtorOk` gains "a
scalar field of a live cell is a literal below `2^64`", which the flow check provides at the
allocation (a raw field is filled from a raw register or a literal). `proj` of a scalar field
writes a raw destination; reset/reuse touch only scanned fields.

### 3.5 Leaves at uniform positions (S4)

A flow from a raw position to a tagged one becomes a **box**: below `2^63` the tagged word, at
or above it a leaf cell holding the word. A flow from tagged to raw is an **unbox**: untag an
immediate, load the scalar of a leaf. In the abstract models the value is the same literal, so
the leaf is a physical artefact the Own heap does not see. Two options:

- **S4a, static leaves.** A leaf is allocated with a static count word (negative), which
  `inc`/`dec`/`isUnique` already treat as a no-op/never-unique (`Rt/Rc/Gen/Procs.lean`).
  `valueWord` becomes a relation over a monotone *leaf map* carried by `HeapHistory`; no
  ownership reasoning is needed and memory safety is immediate (leaves are never freed). Cost:
  16 bytes per boxing, never reclaimed.
- **S4b, counted leaves.** Leaves are dynamic cells counted like any other; the Own checker
  already places `inc`/`dec` on variables of non-immediate shape, so the physical relation
  would track, per root and field, which leaf address represents it. This needs an
  address-level accounting beside `Balance` (two boxings of one number are two cells), which
  is XL.

Recommendation: S4a, measured on EP1 (boxings per verification); S4b only if the leak matters.
Most EP1 words should never box: field elements live in scalar fields (S3), packed arrays
(B3), parameters and results (S1).

## 4. Theorems extended, statements kept

| Theorem | Where | Statement |
| --- | --- | --- |
| `checkOwned_refines`, `checkContractOwned_refines`, `checkOwned_reclaims` (the plan's `OwnedRefines`, `OwnedReclaims`) | `Own/Plain/Proof/Owned` | unchanged; no `Own` file changes (Own does not see layouts) |
| `RcReplay.sound`, `RcReplay.sound_at` (`Recheck/Rc/Proof/ObjectSound.lean`), `runRaw_sound`, `runRaw_sound_at` (`Recheck/Rc/RawReplay.lean`), `verifySound_sound` (`IxCCCorrect/VerifySound.lean`) | `Recheck`, `IxCCCorrect` | unchanged: the export check discharges the new root hypothesis inside (`loaded_call_sim`) |
| `Native.Spec.checked_physical` (whole-code simulation) | `Proof/Native/PhysicalSimulation.lean` | unchanged; `PhysicalAtClock`'s body gains the result flag |
| `Public.Spec`/`lower_correct` chain (`numeric_entry`, `loaded_call_sim`) | `Proof/Physical`, `Recheck/Rc/Proof/LoadedCalls.lean` | unchanged |
| `entry_result`, `main_entry_result`, `entry_eval_sim`, `entry_eval_refines`, `public_entry_eval_sim`, `public_entry_eval_refines`, `recycled_entry`, `recycled_call_and_release(_idle)`, `RecycledPrefix.next_entry`, `recycled_session(_idle)` | internal | **added hypothesis** `tagged : (tablesOf P pairs).rawRet root = false` (sessions: `rets`, per call), beside `entry`; discharged by `ret_of_export` wherever the root is exported (`numeric_entry`, `loaded_call_sim`) |
| `Returned`, `ResultAt` (new optional flag, default `false`), `PhysicalAtClock`, `PhysicalCode` (the running function's flag), `ConsumedCursor.ret`, `Activation.return_value`, `FrameState.resume`, `HeapHistory.resume` (`SlotVal` at the flag), `FrameState.call` (destination flag `= retRaw callee`) | internal | generalised to the flag; at flag `false` each is the old statement up to `SlotVal.tagged`. `Cursor.ret` kept (the array route uses it); `Cursor.retAt`, `return_resume_slot`, `ResultAt.flag`, `tcall_ret`, `ret_of_export` added |
| `rawOk_retRaw` | `Proof/Native/RawFacts.lean` | removed (false once results are raw); replaced by `rawOk_exportRet` and `instrOk_callDest` |
| fences `RcRawWords`, `RcPromotion` | `IxCCTests/Fences` | same axiom sets; new lemmas fenced |

## 5. Staging (each step proved, gated, committed)

| Step | Content | Gate |
| --- | --- | --- |
| **S1** raw results (heap-free functions) | `rawOk` without `rets.isEmpty`; `seed` proposes `rets`; section 3.2 | proofs with no `sorry`; `tests-rt-rc`, `tests-cfg-rc`, `tests-pipeline-rc`; fixture `vs0r` (a `UInt64` returned through a non-tail recursive call with its top bit set) runs natively with Lean's values; ledger and fences |
| **S1b** raw parameters across calls | already admitted by VS0; S1's fixture exercises it through a real call | the same fixture |
| **S2a** frame condition | `RhsSim` frame conjunct; wrapper calls' frame lemmas | `tests-rt`, `tests-rt-rc`; no statement change of `Rt.lower_correct` |
| **S2b** tagged primitives and copies in raw functions | drop those exclusions from `rawFnInstr` | Goldilocks `mul` with `toNat`-free reduction compiles raw |
| **S2c** heap constructs in raw functions | `alloc`, `proj`, `inc`/`dec`, reset/reuse, runtime calls over `Omit`; drop `heapFree` | a word loop that allocates (list of words with values below `2^63`) under `--rc on` |
| **S3** scalar-tail fields | layout per constructor key; `consume` with scalar allocation wrappers; raw `proj`; cell relation | a structure of `UInt64` fields with top bits set, stored and read |
| **S4a** static leaves | `box`/`unbox` at mismatched flows; leaf map | `List UInt64` with top bits set; `Option UInt64` |
| **S5** `Fir.Rep` | stays the frozen side path's; nothing on the RC route reads it | build graph |

## 6. Risks

| # | Risk | Mitigation |
| --- | --- | --- |
| R1 | `Cfg/Rc/Proof` is 49.9K lines; S2 touches every heap-construct proof | the frame condition is one lemma per lowering shape; heap proofs mostly generic in `D` already; do S2 after S1 lands, file by file |
| R2 (handoff R2, K1) | raw layouts change `--rc auto`'s choice (`preferRawWords`) and emitted code, so K1/K2 step counts or policies may move | K1 (`bench-k1`) uses no `UInt64`: `programHasWord64` is false, so neither the layout nor the policy changes; check `check-steps` and the corpus suites at every step; S2 changes code only in functions with raw registers |
| R3 | S1 adds a hypothesis to internal root theorems (`recycled_*`) | each is discharged by `exportOk` in every production caller; recorded as a statement change |
| R4 | A raw result at a tail call to a function with a tagged result | `termOk` requires equal flags; the producer demotes (`demoteTerm`) |
| R5 | Demotion cliff: a word that reaches one tagged position (a generic container) demotes its whole flow class to tagged, where `natOverflow` remains | S4 replaces the failure by boxing; the producer should report demotions (diagnostic) |
| R6 | S4b's address-level accounting | S4a first; measure |
| R7 | The array lane (`rc-arrays`, B3) also lands in `Cfg/Rc` and requires an empty raw layout on its route (`ArrayNative.lower`) | sequence: words S1–S2 before arrays lift that restriction; the array route keeps `rawRet = false` |
