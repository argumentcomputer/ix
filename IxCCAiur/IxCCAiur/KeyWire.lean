import Ix.Cert.MultiStark.UnsegFilter
import Ix.FormalKeyIxa

/-! # Stark-key wire-format sizes of compiled circuits

`layoutKeySize` measures the stark-key circuit of a grouped layout, compiled as `formalKeyOf`
compiles it (`UnsegFilter.keyCircuitOfInput` over `MultiStarkSpec.lowerGroupLayout`), for the
driver's planner. `refuseOverflow` refuses a package whose key cannot be encoded: a circuit of the
key does not fit the wire format's `u16` fields (`KeyCircuit.wireOk`). Only the executable root
`IxCCAiur.Main` imports this module. -/

namespace IxCC.AiurBackend.KeyWire

open Ix.Cert.MultiStark

/-- The node count and lookup-prefix length of the stark-key circuit of the grouped layout `g`
over a field whose package encoding is `encode`, or `none` when the circuit does not compile. -/
def layoutKeySize {F : Type} [Field F] [DecidableEq F] (encode : F → Nat)
    (g : Aiur.Optimized.Grouping.Layout F) : Option (Nat × Nat) :=
  let input := UnsegFilter.mapInput (fun x => (Nat.cast (encode x) : Fp))
    (Aiur.MultiStarkSpec.lowerGroupLayout g)
  match UnsegFilter.keyCircuitOfInput input with
  | .ok kc => some (kc.graph.nodes.size, kc.lookupPrefixLen)
  | .error _ => none

/-- The node count and lookup-prefix length of a key circuit that does not fit the stark-key
wire format, `(0, 0)` for one that does not compile, `none` for one that fits. -/
def overflowOf : Except String CertiFri.P3.Wire.KeyCircuit → Option (Nat × Nat)
  | .ok kc => if kc.wireOk then none else some (kc.graph.nodes.size, kc.lookupPrefixLen)
  | .error _ => some (0, 0)

/-- The index, name, node count and lookup-prefix length of every circuit of the package's key
(`FormalKeyLean.ixaKeyInputs`) that does not fit the stark-key wire format, or whose key circuit
does not compile (reported with sizes `0`). -/
def overflowing (pkg : ByteArray) : Except String (List (Nat × String × Nat × Nat)) := do
  let k ← Ix.FormalKeyLean.ixaKeyInputs pkg
  let tasks := k.inputs.zipIdx.map fun (inp, i) => Task.spawn fun _ =>
    (overflowOf (UnsegFilter.keyCircuitOfInput inp)).map fun (n, p) => (i, inp.name, n, p)
  return tasks.filterMap Task.get

/-- Refuses a package whose key has the circuits `bad` (`overflowing`'s list). -/
def refuseOverflowing (bad : List (Nat × String × Nat × Nat)) : Except String Unit := do
  unless bad.isEmpty do
    let shown := bad.take 8 |>.map fun (i, n, nodes, prefixLen) =>
      s!"{i} ({n}: nodes={nodes}, lookup_prefix_len={prefixLen})"
    throw s!"{bad.length} circuit(s) of its key exceed the stark-key wire format (fewer than \
      65536 nodes and lookup-prefix nodes): \
      {", ".intercalate shown}{if bad.length > 8 then ", …" else ""}"

/-- Refuses a package any circuit of whose key does not fit the stark-key wire format. -/
def refuseOverflow (pkg : ByteArray) : Except String Unit :=
  overflowing pkg >>= refuseOverflowing

end IxCC.AiurBackend.KeyWire
