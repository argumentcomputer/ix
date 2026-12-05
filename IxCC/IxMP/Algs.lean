import IxMP.Mpn.Work
import IxMP.Mpn.Karatsuba
import IxMP.Nat.MulFast
import IxMP.Mpn.Proof.Work
import IxMP.Mpn.Proof.Karatsuba
import IxMP.Nat.Proof.MulFast

/-!
# IxMP's subquadratic multiplication (`IxMP.Algs`, lane A)

The kernels over one work buffer (`IxMP.Mpn.Work`), Karatsuba in that buffer (`IxMP.Mpn.Karatsuba`,
`mulKW_spec` for every threshold) and `IxMP.Natural.mulFast` (`toNat_mulFast`, no side condition),
with their proofs (`IxMP.Mpn.Proof.Work`, `IxMP.Mpn.Proof.Karatsuba`, `IxMP.Nat.Proof.MulFast`).
-/
