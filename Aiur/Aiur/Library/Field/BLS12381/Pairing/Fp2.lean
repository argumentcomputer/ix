import Aiur.Library.Field.BLS12381.Pairing.FqProducts

/-! The quadratic BLS12-381 tower Fq[u]/(u² + 1), using canonical base-field
components. The cubic non-residue is ξ = 1 + u. Every arithmetic result is
constrained by the Fq library. -/
namespace Aiur.Library.Field.BLS12381.Pairing.Fp2
open Aiur

def dependencies : Modules.Program Nat := FqProducts.dependencies.append FqProducts.declarations

def declarations : Modules.Program Nat := aiur_library% dependencies ⟦
module BLS12381Fp2 {
  type Fq = BLS12381Fq::Fq;
  opaque type Fp2 = (Fq, Fq);
  const ZERO: Fp2 = (BLS12381Fq::ZERO, BLS12381Fq::ZERO);
  const ONE: Fp2 = (BLS12381Fq::ONE, BLS12381Fq::ZERO);
  inline fn make(a: Fq, b: Fq) -> Fp2 { (a, b) }
  inline fn coefficients(a: Fp2) -> (Fq, Fq) { a }
  fn from_raw(a: [Field; 10]) -> Fp2 {
    (BLS12381Fq::from_limbs([a[0],a[1],a[2],a[3],a[4]]), BLS12381Fq::from_limbs([a[5],a[6],a[7],a[8],a[9]]))
  }
  inline fn to_raw(a: Fp2) -> [Field; 10] {
    let x = BLS12381Fq::to_limbs(a.0);
    let y = BLS12381Fq::to_limbs(a.1);
    [x[0],x[1],x[2],x[3],x[4],y[0],y[1],y[2],y[3],y[4]]
  }
  fn add(a: Fp2, b: Fp2) -> Fp2 { (BLS12381Fq::add(a.0,b.0), BLS12381Fq::add(a.1,b.1)) }
  fn sub(a: Fp2, b: Fp2) -> Fp2 { (BLS12381Fq::sub(a.0,b.0), BLS12381Fq::sub(a.1,b.1)) }
  fn neg(a: Fp2) -> Fp2 { (BLS12381Fq::neg(a.0), BLS12381Fq::neg(a.1)) }
  fn conjugate(a: Fp2) -> Fp2 { (a.0, BLS12381Fq::neg(a.1)) }
  fn mul(a: Fp2, b: Fp2) -> Fp2 {
    (BLS12381FqProducts::difference(a.0,b.0,a.1,b.1),BLS12381FqProducts::sum(a.0,b.1,a.1,b.0))
  }
  fn square(a: Fp2) -> Fp2 {
    (BLS12381FqProducts::difference(a.0,a.0,a.1,a.1),BLS12381FqProducts::sum(a.0,a.1,a.0,a.1))
  }
  fn mul_fp(a: Fp2, b: Fq) -> Fp2 { (BLS12381Fq::mul(a.0,b), BLS12381Fq::mul(a.1,b)) }
  fn mul_xi(a: Fp2) -> Fp2 { (BLS12381Fq::sub(a.0,a.1), BLS12381Fq::add(a.0,a.1)) }
  fn inverse(a: Fp2) -> Fp2 {
    let norm = BLS12381FqProducts::sum(a.0,a.0,a.1,a.1);
    let inverse = BLS12381Fq::inverse(norm);
    (BLS12381Fq::mul(a.0,inverse), BLS12381Fq::neg(BLS12381Fq::mul(a.1,inverse)))
  }
}
⟧

def program : Modules.Program BLS12381.F := (dependencies.append declarations).toField BLS12381.F
end Aiur.Library.Field.BLS12381.Pairing.Fp2
