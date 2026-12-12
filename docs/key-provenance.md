# Verifying-key provenance

This note states exactly what is proved about the verifying keys of the certified Aiur programs
(IxVM, recursive verifier, aggregation), what is established by evaluation, and what is assumed.

## The chain

1. **Lean computes the key.** `Ix.Cert.MultiStark.FormalKey.formalKeyOf params inputs tables`
   computes a whole verifying key (`CertiFri.P3.Wire.Key`) in Lean:
   - `inputs = lowerFullInputs callableId plan fixedMaps romWidths logBlowup segmented romLayout`,
     the circuit inputs of the Lean lowering mirror (`Aiur.MultiStarkSpec`), from the plan the
     Lean exporter computes for the program;
   - each circuit's constraint graph by `KeyGraph.compileGraph`, a port of multi-stark's interning
     compiler (`multi-stark/src/graph.rs`, `compile`): lookups interned first, hash-consing with
     commutative normalization, constant folding, canonical (sorted, deduplicated) roots;
   - lookups in the order the Lean `retune` leaves them, group sizes from `retune`, and the
     recorded constraint degree recomputed as the key's own check does;
   - the preprocessed commitment as CertiFRI's `FixedKeygen.fixedRoot` of
     `FixedTables.fixedTrace sys (Source.fixedTables …)`;
   - the digest `vkDigestOf`.
   It fails closed unless the key passes `Key.check`, `Key.wireOk` and, with fixed traces,
   `FixedTables.fixedCheck`.

   For IxVM the key is computed from a certified compilation: `IxVMKey.buildExported` builds an
   `IxVM.CompiledCert` whose plan is the exporter's grouping (plan certificate and depth plan
   checked fail-closed), and `formalKeyOfCert cert ex` keys `cert.plan`. It also fails closed
   unless the entry function has index `entryIndex` and the plan facts the IxVM bridge consumes
   hold (`planKeyCheck`: distinct circuit names, ROM widths distinct and below `2 ^ 63`, memory
   widths below `2 ^ 63`, boolean lookup enables, the key's `MEMSEG` widths among the ROM
   widths, ROM lane weights). `formalKeyOfCert_spec` turns a successful computation into those
   facts plus `KeyGraphRefinesLowering key (lowerFullSystem … cert.plan …)`.

2. **Kernel-checked: the computed key refines the lowering.**
   `formalKeyOf_refines_lowerFullSystem : formalKeyOf params (lowerFullInputs …) tables = .ok k →
   KeyGraphRefinesLowering k (lowerFullSystem … params.logBlowup segmented goldilocksExtDegree …)`.
   `KeyGraphRefinesLowering key lowered` holds when, circuit by circuit, the shapes agree, the graph
   is plain, all graph roots vanish under `sweep ι` iff all lowered constraints vanish under
   `embed`, and the graph's lookups sweep in order to the lowered lookups, for every commutative
   ring, every `ι` agreeing with a ring homomorphism `embed` on `toFelt`, and every row valuation.
   `keyBytes_refines_lowerFullSystem` adds: bytes equal to `encodeKey k` decode (`decodeKey`) to
   `k`. Axioms: `propext`, `Classical.choice`, `Quot.sound` only
   (`Ix/Cert/MultiStark/FormalKeyAudit.lean`).

3. **Established by evaluation, not by the kernel: the key in use is that key.** The equation
   `encodeKey (formalKey P) = keyBytes P` for the shipped program `P` is checked by running
   compiled Lean (`lake run check-formal-keys`), which computes the Lean key, encodes it and
   requires its BLAKE3 digest to equal the pinned key digest in `tools/formal-aiur.keys` (and the
   bytes the prover library derives). The kernel cannot check this equation: the term is the whole
   IxVM key and `native_decide` is not used.

   Recomputing the IxVM key from source in Lean (plan export, lowering, graph compilation, fixed
   root) takes minutes, so it runs once per pin change in CI, not in every `ix verify`.

4. **At verification time.** `ix verify` requires `BLAKE3(keyBytes) = pin` for the key it verifies
   against and decodes those bytes with `decodeKey`.

## Rust's frontend folds

multi-stark's frontend `Expr` operators fold constants while a circuit is built
(`multi-stark/src/expr.rs`), so the graph compiler interns the leaves of the folded expression,
not of the tree the lowering describes. `compileGraph` therefore compiles `AirExpr.ofOps e`
(`Ix/Cert/MultiStark/ExprOps.lean`) for every constraint and lookup expression; the refinement
theorem still concerns `lowerFullSystem`, through `eval_map_ofOps`.

## Trust boundary

A theorem consuming `KeyGraphRefinesLowering k lowered` applies to the key used by `ix verify`
under exactly these facts, none of them proved in the kernel:

| Fact | How it holds |
|---|---|
| `formalKeyOf params (lowerFullInputs …) tables = .ok k` for the shipped program, with the plan, maps and widths named in the theorem | evaluated by compiled Lean in `check-formal-keys` |
| `BLAKE3(encodeKey k) = pin` | evaluated by compiled Lean in `check-formal-keys` |
| `BLAKE3(keyBytes) = pin` for the bytes `ix verify` uses | runtime check in `ix verify` |
| `BLAKE3(a) = BLAKE3(b) → a = b` on these inputs | assumption: collision resistance of BLAKE3 |
| The compiled Lean code computes what the Lean definitions denote | assumption: Lean compiler and runtime (the same trust as running the Lean verifier) |

The first two rows hold whenever `tools/formal-aiur.keys` matches the current key layout and
programs (`lake env lean --run Scripts/CheckFormalKeys.lean` passes). In Release `0.5.0`,
`tools/formal-aiur.keys` is pinned for Protocol `v6` key layout v7 and the K-lane-weighted
MultiStark circuits (`ixvm-a`, `ixvm-c`, `verifier`, `aggregation`, plus the six `1 compiled-trace-v1`
Endpoint 1 shrinker pins).

The Lean side of the gate is
`lake env lean --run Tests/Ix/KeyParity.lean pins tools/formal-aiur.keys`. For one program,
use `… source <ixvm-a|verifier|aggregation> [rust.key]`, or compare a package against a Rust key
with `… ixa <pkg.ixa> <rust.key>`.

The Rust key builder is outside the boundary: its output is used only after its digest equals
the digest of the Lean key. A Rust key that differs from the Lean key in any byte fails the pin.

### Multi-Hop `LeanTiling2V1` & Compiled-IxVM (`ixvm-c`) Pins

- **`1..=8`-hop `lean-tiling2-v1` outer shrinker keys:** `Ix.Cert.ProgramBridge.OuterTiling2Key`
  defines the canonical shrinker VK preimage and digest for both transparent (`--stark`,
  `outerTiling2ShrinkerVkPreimage` / `outerTiling2ShrinkerVkDigest`) and hiding (`--stark-zk`,
  `outerZkTiling2ShrinkerVkPreimage` / `outerZkTiling2ShrinkerVkDigest`), proving mode separation
  (`outerTiling2ShrinkerVkPreimage_ne_zk`). `AiurPins` in `crates/stark-shrinker/src/aiur_shrinker.rs`
  admits `1..=8`-hop `lean-tiling2-v1` lines in `tools/formal-aiur.keys` alongside `1 compiled-trace-v1`;
  at verify time `ix verify` accepts `--outer-vk`, `--outer-vk-digest`, `--outer-meta`, and
  `--outer-meta-digest` (both digests required without `--dev-keys` for file paths; 64-hex store
  addresses self-authenticate), checked live by `OuterCompact.outerAcceptsStrict`,
  `OuterCompact.outerKeyChecksPinnedVk`, `OuterCompact.outerClaimOkTiling2Checked`, and
  `FormalAggregate.validateOuterInputs`. No `lean-tiling2-v1` ladder is pinned in
  `tools/formal-aiur.keys` yet (`tools/ep1-tiling2/manifest.json` currently has `"hops": 0`), so
  proving/verifying `lean-tiling2-v1` ladders requires `--dev-keys` or explicit
  `--outer-vk-digest` / `--outer-meta-digest` flags until the final ladder is frozen and pinned.
- **Compiled IxVM (`ixvm-c`):** No `ixvm-c` line is committed in `tools/formal-aiur.keys` yet;
  production callers verifying compiled IxVM artifacts pass explicit `--ixvm-compiled-digest` /
  `--ixvm-compiled-vk-digest` (plus `--ixvm-compiled-pin` and `--ixvm-compiled-entry` on pure-Lean
  `--aggregate` verification) unless `--dev-keys` is given.

## Consuming the predicate

`circuitAirSatisfied_of_refines` (`Ix/Cert/MultiStark/KeyGraphBridge.lean`) is
`circuitAirSatisfied_of_not_constraintFail` with the syntactic hypothesis
`sys.circuits = compiled.map compileToCertiFriCircuit` replaced by
`sys.circuits = key.circuits.map KeyCircuit.toCircuit` and `KeyGraphRefinesLowering key compiled`,
for `ofBase := toFelt` (`Goldilocks.toZMod (toFelt x) = x`, `toZMod_toFelt`). The lookup half of
the predicate (`CircuitRefines.lookups`) replaces `sweep_compileToCertiFriCircuit_lookups` in the
same way for `circuitItems_eq_compiledCircuitItems`.

## Fixed tables

`Ix/Cert/MultiStark/FixedTablesLowering.lean` relates the fixed traces the commitment is computed
from (`FixedTables.Source.fixedTables`) to the lowered fixed-table circuits
(`lowerFixedTables (fixedMapsOfBytecode b)`): same groups in the same order, same shapes, same
column offsets, and the lowered lookups evaluate on the fixed rows to the map claims
(`fixedTablesValid_ofBytecode`).

For the IxVM key, `keyOfPlan` runs the two checks that theorem needs, fail-closed, against the
consumer's system `Depth.system cert.cfg cert.prepared.system`: `Source.shapeOk` and
`claimsCoveredB` (every fixed-table row is an encoded map claim of that system). From them,
`formalKeyOfCert_fixedTableSem` (`Ix/Cert/MultiStark/CertFixedTables.lean`) concludes the bridge's
`FixedTableSem sys T (Depth.system …) callableId nFn (lowerFixedTables fixedMaps 2)` with
`T = fixedTrace sys (fixedSourceOf ZMod.val bc).fixedTables`, together with a disjunction about
the commitment: either `key.preprocessedCommit = some #[fixedRoot sys T]`, or the key has no
fixed-table commitment and every lowered fixed table has height `0` (then `FixedTableSem` holds
vacuously). `formalKeyOfCert` does not itself require a commitment. A consumer that needs the
first disjunct takes `key.preprocessedCommit.isSome = true` as one explicit check on the key; it
holds for the real IxVM key, which commits to its fixed tables, and `Tests/Ix/KeyParity.lean`
evaluates it whenever it computes that key.

## Not covered

The plan's own certificates (`checkDepthPlan`, enables, distinct names), which the exporter runs
and fails closed on; and the parameters' admissibility
(`keyedBaseOk`, `keyedPlainOk`, `queryPowBits = 20`), which are separate runtime checks.

## Regenerating the pins

Whenever a certified Aiur program or key layout changes, `Scripts/CheckFormalKeys.lean` fails
until the pins in `tools/formal-aiur.keys` are reviewed and regenerated. Regeneration runs the
Rust key builder, which needs the `ix_rs` static library:

```sh
# 1. Build the Rust side and the pin-file generator. In a checkout without `target/`
#    this is a cold `cargo build --release` of the `ix_rs` crate graph (Lake drives
#    it as a dependency of the `formal-keys` executable), and the build directory
#    takes several GB of disk.
lake build formal-keys

# 2. Regenerate the pin file from the Rust keys, then require the keys Lean computes
#    from the program sources to have the same digests. The Lean half runs
#    `Tests/Ix/KeyParity.lean pins` in the interpreter and takes tens of minutes
#    for the three programs, most of it the fixed-table commitment.
lake env lean --run Scripts/CheckFormalKeys.lean --update

# 3. Review the diff of tools/formal-aiur.keys and commit it on its own.
git diff tools/formal-aiur.keys
```

The update fails, leaving the gate red, if a Lean key differs from the Rust key. In that case
`lake env lean --run Tests/Ix/KeyParity.lean source <ixvm|verifier|aggregation> <rust.key>`
reports the first differing circuit and node.
