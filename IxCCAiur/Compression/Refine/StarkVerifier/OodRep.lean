import IxCCAiur.Compression.Refine.Rep.Names
import IxCCAiur.Compression.Refine.Pcs.FriExt
import Ix.Cert.MultiStarkSource.FriFold
import Ix.Cert.MultiStarkSource.Rows
import Ix.Cert.MultiStarkSource.Obs.MStarkVerifier1
import Ix.Cert.MultiStarkSource.Obs.MStarkVerifier2
import Ix.Cert.MultiStarkSource.Obs.MStarkVerifier3
import Ix.Cert.MultiStarkSource.Obs.MLib
import Ix.Cert.MultiStarkSource.Obs.Sv1Ood

/-! # The out-of-domain check: side conditions and the extension arithmetic (`Refine.StarkVerifier`)

The out-of-domain check of `StarkVerifier` reads the key's circuits and the proof's opened rows,
held in the deployed heap as in `Refine.Rep` (`RepSysCircuitList`, `RepOpenedRound`, …). Where the deployed check and
the mirror `CompressWrapPure.oodLoop` differ on inputs a decoded key or proof never has, the
refinement lemmas take the facts the decoders establish:

* `CircuitWf c`: the node count is the length of the node list, every node's operands precede
  it, a variable node names one of the six row lists (`src < 3`, `off < 2`), there are fewer
  than `2^16` lookups, the lookup group size is in `1 ..= 8`, and the circuit has a fixed
  trace width exactly when it has a fixed trace height (`readSysCircuit`, `readOneSysNode`);
* `OodKeyOk cs is`: every circuit is well formed, and a circuit with a fixed-trace index has a
  fixed trace (`prepHeight ≠ 0`, `trailerShapeOk`);
* `RoundShort r`, `PrepShort p`: every opened row has fewer than `p` entries, since the deployed
  check compares row lengths in the field (`readOpenedRound` reads counts below `2^32`).

The extension arithmetic of the mirror is related to the deployed values through
`Refine.Pcs` (`extV e = egV (toF3 e)`). -/

set_option autoImplicit false

namespace Refine.StarkVerifier

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure
open MultiStark (F)

/-! ## The key -/

/-- The well-formedness of node `j` of a circuit. -/
def NodeOk (j : Nat) : SysNode → Prop
  | .var s o _ => s < 3 ∧ o < 2
  | .add a b => a < j ∧ b < j
  | .sub a b => a < j ∧ b < j
  | .mul a b => a < j ∧ b < j
  | .neg a => a < j
  | _ => True

/-- Every node of a list is well formed at its position. -/
def NodesOk (ns : SysNodeList) : Prop :=
  ∀ j, j < sysNodeListLen ns → NodeOk j (sysNodeLookup ns j)

/-- **A circuit the key reader accepts.** -/
def CircuitWf (c : SysCircuit) : Prop :=
  c.nodeCount = sysNodeListLen c.nodes ∧ NodesOk c.nodes ∧
    sysLookupListLen c.lookups < 2 ^ 16 ∧ 1 ≤ c.lookupGroupSize ∧ c.lookupGroupSize ≤ 8 ∧
    (c.prepWidth = 0 ↔ c.prepHeight = 0)

/-- **The circuits and fixed-trace indices the out-of-domain loop walks**: each circuit well
formed, and an index only for a circuit with a fixed trace. -/
def OodKeyOk : SysCircuitList → OptIdxList → Prop
  | .cons c cs, .cons pi pis => CircuitWf c ∧ (pi = .noIdx ∨ c.prepHeight ≠ 0) ∧ OodKeyOk cs pis
  | _, _ => True

/-! ## The proof -/

/-- **Every row of an opened round has fewer than `p` entries.** -/
def RoundShort (r : OpenedRound) : Prop :=
  ∀ m ∈ r.toL, ∀ row ∈ m.toL, extGlListLen row < p

/-- The fixed round, if any, is short. -/
def PrepShort : PreprocessedOpt → Prop
  | .noPreprocessed => True
  | .somePreprocessed r => RoundShort r

end Refine.StarkVerifier
