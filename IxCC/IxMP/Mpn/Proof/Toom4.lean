import IxMP.Mpn.Proof.Toom4Mul
import IxMP.Mpn.Proof.Toom4Sqr

/-!
# Toom-4 multiplies and squares (`IxMP.Mpn.Proof.Toom4`)

Thin re-export barrel over the split Toom-4 proof modules (`Toom4Base`, `Toom4Eval`,
`Toom4InterpEven`, `Toom4InterpOdd`, `Toom4Combine`, `Toom4Finish`, `Toom4Mul`, `Toom4Sqr`):
* `divExact5InW_spec`: when `5` divides `w[d, n)`, `5 · w'[d, n) = w[d, n)`;
* `toom4_poly_ident`, `toom4_eval_signed`, `toom4_half_ident`, `toom4_evenodd_{1,2}`:
  the 7-point polynomial identities over `Nat`;
* `mulT4W_spec`: for all thresholds `t2, t3, t4`, `mulT4W t2 t3 t4 w d a b n m s` satisfies `MulPost`
  under `MulPre`;
* `sqrT4W_spec`: for all thresholds `t2, t3, t4`, `sqrT4W t2 t3 t4 w d a n s` satisfies `SqrPost`
  under `SqrPre`.

Strictly standard three axioms (`[propext, Classical.choice, Quot.sound]`).
-/

namespace IxMP.Mpn

/-- info: 'IxMP.Mpn.divExact5InW_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.divExact5InW_spec

/-- info: 'IxMP.Mpn.mulT4W_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.mulT4W_spec

/-- info: 'IxMP.Mpn.sqrT4W_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.sqrT4W_spec

end IxMP.Mpn
