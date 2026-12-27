import IxMP.Mpn.Work
import IxMP.Mpn.Karatsuba
import IxMP.Mpn.WorkShift
import IxMP.Mpn.Toom3
import IxMP.Mpn.Toom4
import IxMP.Mpn.NttFast
import IxMP.Mpn.NttMul
import IxMP.Mpn.Sqr
import IxMP.Mpn.Barrett
import IxMP.Mpn.Hgcd
import IxMP.Mpn.MontModPow
import IxMP.Nat.MulFast
import IxMP.Mpn.Proof.Work
import IxMP.Mpn.Proof.Karatsuba
import IxMP.Mpn.Proof.WorkShift
import IxMP.Mpn.Proof.Toom3
import IxMP.Mpn.Proof.Toom4
import IxMP.Mpn.Proof.NttDft
import IxMP.Mpn.Proof.NttFast
import IxMP.Mpn.Proof.NttMul
import IxMP.Mpn.Proof.Sqr
import IxMP.Mpn.Proof.Barrett
import IxMP.Mpn.Proof.Hgcd
import IxMP.Mpn.Proof.MontModPow
import IxMP.Nat.Proof.MulFast

/-!
# IxMP subquadratic arithmetic (`IxMP.Algs`)

Work-buffer kernels (`IxMP.Mpn.Work`: 4-row `addMul4RowW`/`addRows4W`), Karatsuba
(`IxMP.Mpn.Karatsuba`), Toom-3 (`IxMP.Mpn.Toom3`), Toom-4 (`IxMP.Mpn.Toom4`), exact 3-prime
64-bit NTT convolution (`IxMP.Mpn.NttMul`), squaring (`IxMP.Mpn.Sqr`), Barrett / Newton division
(`IxMP.Mpn.Barrett`), recursive half-GCD (`IxMP.Mpn.Hgcd`), CIOS Montgomery modular exponentiation
(`IxMP.Mpn.MontModPow`), and `IxMP.Natural.{mulFast, sqrFast}` with all soundness proofs strictly
within `[propext, Classical.choice, Quot.sound]`.
-/
