import IxMP.Mpn.Work
import IxMP.Mpn.Karatsuba
import IxMP.Mpn.WorkShift
import IxMP.Mpn.Toom3
import IxMP.Mpn.Sqr
import IxMP.Nat.MulFast
import IxMP.Mpn.Proof.Work
import IxMP.Mpn.Proof.Karatsuba
import IxMP.Mpn.Proof.WorkShift
import IxMP.Mpn.Proof.Toom3
import IxMP.Mpn.Proof.Sqr
import IxMP.Nat.Proof.MulFast

/-!
# IxMP's subquadratic multiplication (`IxMP.Algs`, lane A)

The kernels over one work buffer (`IxMP.Mpn.Work`), Karatsuba in that buffer (`IxMP.Mpn.Karatsuba`,
`mulKW_spec` for every threshold), squaring (`IxMP.Mpn.Sqr`, `sqrKW_spec`) and `IxMP.Natural.mulFast`,
`sqrFast` (`toNat_mulFast`, `toNat_sqrFast`, no side condition),
with their proofs (`IxMP.Mpn.Proof.Work`, `IxMP.Mpn.Proof.Karatsuba`, `IxMP.Mpn.Proof.Sqr`,
`IxMP.Nat.Proof.MulFast`).
-/
