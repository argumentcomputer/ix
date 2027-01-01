import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVM128.Core
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVM128.PerChip

/-!
# Concrete 123–124-Bit Security Corollaries for Certified Compiled IxVM (`--params-entry`)

Barrel module re-exporting:
- `IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVM128.Core`: Tracks 1–3 (`CertifiedIxVMLinkedBelow`,
  direct driver-certified, and parametric `rowCap ≤ 2^39` 124-bit / 123-bit & `VSet.{u}` `no-False`
  corollaries).
- `IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVM128.PerChip`: Track 4 (shipped per-chip fused +
  stream-eliminated 124-bit / 123-bit capstones and `#guard_msgs` axiom fences).
-/
