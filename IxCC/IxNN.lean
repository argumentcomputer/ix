import IxFP
import IxNN.Tensor
import IxNN.Quant
import IxNN.MatMul
import IxNN.Elemwise
import IxNN.RMSNorm
import IxNN.Softmax
import IxNN.RoPE
import IxNN.Attention

/-!
# IxNN

Batch-invariant, thread-invariant, prefix-cache-invariant deterministic neural-network
kernels and machine-checked capstones built directly over `IxFP` (zero Mathlib).
-/
