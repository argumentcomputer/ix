import IxCCTests.EvalCert.FibCompile
import IxCCTests.Recheck.Kernel.Support

/-! # Kernel-evaluation probes of `IxCC.Compile.compile` on fib

Each probe is a closed `Bool` that is `true` exactly when a prefix of
`compile`'s path, applied to the fib closure, succeeds (or, for `compile`,
returns the executable the native run returns). `IxCCTests.EvalCert.KernelProbe`
reduces them with Lean's kernel (`Lean.Kernel.whnf`, the reducer `decide +kernel`
runs) and, when one is stuck, walks to the constant it is stuck on. Manual: no
library imports this module. -/

namespace IxCCTests.EvalCert.Probes

open IxCC IxCCTests.EvalCert.FibCompile IxCCTests.Recheck.Kernel

/-- The closure's bytes, read back: its size. -/
noncomputable def pSize : Bool := envBytes.size == 72267

/-- The sum of the first `k` bytes of the closure, read by index as the decoder reads
them (`ByteArray` is a `List` underneath in the kernel, so each read walks the
prefix). -/
noncomputable def sumPrefix (k : Nat) : Nat :=
  (List.range k).foldl (fun s i => s + envBytes[i]!.toNat) 0

noncomputable def pSum1K : Bool := Nat.ble 0 (sumPrefix 1024)
noncomputable def pSum4K : Bool := Nat.ble 0 (sumPrefix 4096)
noncomputable def pSum16K : Bool := Nat.ble 0 (sumPrefix 16384)

/-- BLAKE3 (`Blake3.Pure`, as the decoder hashes every object) of the first 1 KiB. -/
noncomputable def pBlake1K : Bool :=
  Nat.ble 0 ((Ixon.Address.blake3Pure ⟨e0.toArray⟩).hash.data.toList.foldl (fun s b => s + b.toNat) 0)

/-- A `Std.HashMap` keyed by addresses, as the decoder's tables are (stuck: the walk
shows where). -/
noncomputable def pHashAddr : Bool :=
  (((∅ : Std.HashMap Ixon.Address Nat).insert target 1).get? target) == some 1

/-- The envelope decoded (`Ixon.V3.decodeAnonymousEnv`: every constant and blob under its address). -/
noncomputable def pDecode : Bool := (Ixon.V3.decodeAnonymousEnv envBytes).isOk

/-- The certified kernel's acceptance of the decoded environment (`Src.KernelFront.accept`). -/
noncomputable def pAccept : Bool :=
  match Ixon.V3.decodeAnonymousEnv envBytes with
  | .ok env => (Src.KernelFront.accept env Src.KernelFront.defaultLimits).isOk
  | .error _ => false

/-- Ingress: decoding, the certified kernel's acceptance, the mode check, hints, reach, reading. -/
noncomputable def pIngress : Bool := (Compile.ingress envBytes target Src.KernelFront.defaultLimits).isOk

/-- `check`: ingress, the producer and the certificate checker. -/
noncomputable def pCheck : Bool := (Compile.check envBytes target {}).isOk

/-- The whole compile, against the native run's executable. -/
noncomputable def pCompile : Bool :=
  decide ((Compile.compile envBytes target {}).map (fun o => o.exe.data.toList) = .ok exe)

end IxCCTests.EvalCert.Probes
