import Ix.Cert.MultiStark.GraphAirBridge
import Ix.Cert.IxVMBridge.Sharded
import CryptixProofs.CertiFRI.Exec.Stark.BaseFieldStatement

set_option autoImplicit false

/-! # Base-field views of a batch preamble and of its stage-1 tables

The CertiFRI statements are about a `BatchPreamble Goldilocks Digest` and, in their base-field
form (`Cryptix.CertiFRI.Exec.Stark.StageOneTables`), about tables `t q r i : Goldilocks`, one per pair
`q = (shard, header, (circuit, position))` of `shardPairs pre`. The Aiur statements are about
`Fp = ZMod p` (`Ix.Cert.MultiStark.Fp`): ledgers of `(multiplicity, message)` pairs and traces
`CircuitTrace Fp`, one list per circuit (`Ix.Cert.IxVMBridge.LoweredSystemSatisfiedSharded`).
This file reads the former as the latter through `Goldilocks.toZMod`.

* `msgItemsFp`, `msgLedger`: the batch messages as base-field items and as a ledger.
* `batchClaimsFp`: the claims of every shard, in shard order.
* `tableTrace`: the `CircuitTrace` of one stage-1 table of a circuit of the key: main columns
  after the fixed columns, both read through `Goldilocks.toZMod`, zero beyond the circuit's
  widths.
* `shardTraces`: the traces of every circuit index `ci < n`, one per pair of `shardPairs pre`
  whose circuit is `ci`, in the order of `shardPairs`.
-/

namespace Ix.Cert.IxVMBridge

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Exec.Stark
open Aiur.MultiStarkBridge
open Aiur.Tiling (Ledger)
open Ix.Cert.MultiStark (Fp itemsLedger)

/-- The messages of a batch as base-field `(multiplicity, message)` items. -/
def msgItemsFp (pre : BatchPreamble Goldilocks Digest) : List (Fp × List Fp) :=
  pre.messages.toList.map fun m =>
    (Goldilocks.toZMod m.multiplicity, m.args.toList.map Goldilocks.toZMod)

/-- The ledger of the messages of a batch. -/
noncomputable def msgLedger (pre : BatchPreamble Goldilocks Digest) : Ledger Fp :=
  itemsLedger (msgItemsFp pre)

/-- The public claims of every shard of a batch, in shard order, as base-field messages. -/
def batchClaimsFp (pre : BatchPreamble Goldilocks Digest) : List (List Fp) :=
  pre.headers.toList.flatMap fun h => h.claims.toList.map fun c => c.toList.map Goldilocks.toZMod

/-- **The trace of a stage-1 table** `t : row → column → Goldilocks` of `2 ^ k` rows of the key
circuit `kc`, in the layout `fixed ++ main`: main column `j` is table column
`kc.preprocessedWidth + j`, fixed column `j` is table column `j`, each zero beyond its width. -/
def tableTrace (kc : Cryptix.CertiFRI.Stark.Circuit Goldilocks) (k : ℕ) (t : ℕ → ℕ → Goldilocks) :
    CircuitTrace Fp where
  height := 2 ^ k
  mainRow r j := if j < kc.mainWidth then Goldilocks.toZMod (t r (kc.preprocessedWidth + j)) else 0
  prepRow r j := if j < kc.preprocessedWidth then Goldilocks.toZMod (t r j) else 0

/-- **The traces of a batch, circuit by circuit**: for every circuit index `ci < n`, the traces
of the tables `t q` of the pairs `q` of `shardPairs pre` whose circuit is `ci`, in shard order,
each of `2 ^ k` rows for the log height `k` its header records. -/
def shardTraces (sys : System Goldilocks Digest) (pre : BatchPreamble Goldilocks Digest)
    (t : ℕ × ShardHeader Goldilocks Digest × (ℕ × ℕ) → ℕ → ℕ → Goldilocks) (n : ℕ) :
    List (List (CircuitTrace Fp)) :=
  (List.range n).map fun ci =>
    ((shardPairs pre).filter fun q => q.2.2.1 == ci).map fun q =>
      tableTrace (sys.circuits.getD ci default) (q.2.1.logDegrees.getD q.2.2.2 0) (t q)

end Ix.Cert.IxVMBridge
