import Aiur.Library.Field.BLS12381.Pairing.Fp2

/-! The cubic tower Fq2[v]/(v³ - (1+u)). -/
namespace Aiur.Library.Field.BLS12381.Pairing.Fp6
open Aiur

def dependencies : Modules.Program Nat := Fp2.dependencies.append Fp2.declarations

def declarations : Modules.Program Nat := aiur_library% dependencies ⟦
module BLS12381Fp6 {
  type Fp2 = BLS12381Fp2::Fp2;
  opaque type Fp6 = (Fp2, Fp2, Fp2);
  const ZERO: Fp6 = (BLS12381Fp2::ZERO, BLS12381Fp2::ZERO, BLS12381Fp2::ZERO);
  const ONE: Fp6 = (BLS12381Fp2::ONE, BLS12381Fp2::ZERO, BLS12381Fp2::ZERO);
  inline fn make(a: Fp2, b: Fp2, c: Fp2) -> Fp6 { (a,b,c) }
  inline fn coefficients(a: Fp6) -> (Fp2,Fp2,Fp2) { a }
  fn from_raw(a: [Field; 30]) -> Fp6 {
    (BLS12381Fp2::from_raw([a[0],a[1],a[2],a[3],a[4],a[5],a[6],a[7],a[8],a[9]]),
     BLS12381Fp2::from_raw([a[10],a[11],a[12],a[13],a[14],a[15],a[16],a[17],a[18],a[19]]),
     BLS12381Fp2::from_raw([a[20],a[21],a[22],a[23],a[24],a[25],a[26],a[27],a[28],a[29]]))
  }
  inline fn to_raw(a: Fp6) -> [Field; 30] {
    let x=BLS12381Fp2::to_raw(a.0); let y=BLS12381Fp2::to_raw(a.1); let z=BLS12381Fp2::to_raw(a.2);
    [x[0],x[1],x[2],x[3],x[4],x[5],x[6],x[7],x[8],x[9],y[0],y[1],y[2],y[3],y[4],y[5],y[6],y[7],y[8],y[9],z[0],z[1],z[2],z[3],z[4],z[5],z[6],z[7],z[8],z[9]]
  }
  fn add(a: Fp6,b: Fp6)->Fp6 { (BLS12381Fp2::add(a.0,b.0),BLS12381Fp2::add(a.1,b.1),BLS12381Fp2::add(a.2,b.2)) }
  fn sub(a: Fp6,b: Fp6)->Fp6 { (BLS12381Fp2::sub(a.0,b.0),BLS12381Fp2::sub(a.1,b.1),BLS12381Fp2::sub(a.2,b.2)) }
  fn neg(a: Fp6)->Fp6 { (BLS12381Fp2::neg(a.0),BLS12381Fp2::neg(a.1),BLS12381Fp2::neg(a.2)) }
  fn mul_v(a: Fp6)->Fp6 { (BLS12381Fp2::mul_xi(a.2),a.0,a.1) }
  fn mul_fp2(a: Fp6,b: Fp2)->Fp6 { (BLS12381Fp2::mul(a.0,b),BLS12381Fp2::mul(a.1,b),BLS12381Fp2::mul(a.2,b)) }
  fn mul(a: Fp6,b: Fp6)->Fp6 {
    let aa=BLS12381Fp2::mul(a.0,b.0); let bb=BLS12381Fp2::mul(a.1,b.1); let cc=BLS12381Fp2::mul(a.2,b.2);
    let cross12=BLS12381Fp2::sub(BLS12381Fp2::sub(BLS12381Fp2::mul(BLS12381Fp2::add(a.1,a.2),BLS12381Fp2::add(b.1,b.2)),bb),cc);
    let cross01=BLS12381Fp2::sub(BLS12381Fp2::sub(BLS12381Fp2::mul(BLS12381Fp2::add(a.0,a.1),BLS12381Fp2::add(b.0,b.1)),aa),bb);
    let cross02=BLS12381Fp2::sub(BLS12381Fp2::sub(BLS12381Fp2::mul(BLS12381Fp2::add(a.0,a.2),BLS12381Fp2::add(b.0,b.2)),aa),cc);
    (BLS12381Fp2::add(aa,BLS12381Fp2::mul_xi(cross12)),BLS12381Fp2::add(cross01,BLS12381Fp2::mul_xi(cc)),BLS12381Fp2::add(cross02,bb))
  }
  fn square(a: Fp6)->Fp6 {
    let s0=BLS12381Fp2::square(a.0);
    let t1=BLS12381Fp2::mul(a.0,a.1); let s1=BLS12381Fp2::add(t1,t1);
    let s2=BLS12381Fp2::square(BLS12381Fp2::add(BLS12381Fp2::sub(a.0,a.1),a.2));
    let t3=BLS12381Fp2::mul(a.1,a.2); let s3=BLS12381Fp2::add(t3,t3);
    let s4=BLS12381Fp2::square(a.2);
    (BLS12381Fp2::add(s0,BLS12381Fp2::mul_xi(s3)),BLS12381Fp2::add(s1,BLS12381Fp2::mul_xi(s4)),
     BLS12381Fp2::sub(BLS12381Fp2::sub(BLS12381Fp2::add(BLS12381Fp2::add(s1,s2),s3),s0),s4))
  }
  fn mul_01(a: Fp6,c0: Fp2,c1: Fp2)->Fp6 {
    let aa=BLS12381Fp2::mul(a.0,c0); let bb=BLS12381Fp2::mul(a.1,c1);
    let t0=BLS12381Fp2::add(aa,BLS12381Fp2::mul_xi(BLS12381Fp2::sub(BLS12381Fp2::mul(c1,BLS12381Fp2::add(a.1,a.2)),bb)));
    let t1=BLS12381Fp2::sub(BLS12381Fp2::sub(BLS12381Fp2::mul(BLS12381Fp2::add(c0,c1),BLS12381Fp2::add(a.0,a.1)),aa),bb);
    let t2=BLS12381Fp2::add(BLS12381Fp2::sub(BLS12381Fp2::mul(c0,BLS12381Fp2::add(a.0,a.2)),aa),bb);
    (t0,t1,t2)
  }
  fn mul_1(a: Fp6,c1: Fp2)->Fp6 { (BLS12381Fp2::mul_xi(BLS12381Fp2::mul(a.2,c1)),BLS12381Fp2::mul(a.0,c1),BLS12381Fp2::mul(a.1,c1)) }
  fn inverse(a: Fp6)->Fp6 {
    let c0=BLS12381Fp2::sub(BLS12381Fp2::square(a.0),BLS12381Fp2::mul_xi(BLS12381Fp2::mul(a.1,a.2)));
    let c1=BLS12381Fp2::sub(BLS12381Fp2::mul_xi(BLS12381Fp2::square(a.2)),BLS12381Fp2::mul(a.0,a.1));
    let c2=BLS12381Fp2::sub(BLS12381Fp2::square(a.1),BLS12381Fp2::mul(a.0,a.2));
    let norm=BLS12381Fp2::add(BLS12381Fp2::mul(a.0,c0),BLS12381Fp2::mul_xi(BLS12381Fp2::add(BLS12381Fp2::mul(a.2,c1),BLS12381Fp2::mul(a.1,c2))));
    let inverse=BLS12381Fp2::inverse(norm);
    (BLS12381Fp2::mul(c0,inverse),BLS12381Fp2::mul(c1,inverse),BLS12381Fp2::mul(c2,inverse))
  }
  fn frobenius1(a: Fp6)->Fp6 {
    let c1=BLS12381Fp2::from_raw([0,0,0,0,0,1208880566601148425874092,74236587323667298078537,630390490224069609072997,1114520032958814913669645,1873798617647539865]);
    let c2=BLS12381Fp2::from_raw([1208880566601148425874093,74236587323667298078537,630390490224069609072997,1114520032958814913669645,1873798617647539865,0,0,0,0,0]);
    (BLS12381Fp2::conjugate(a.0),BLS12381Fp2::mul(BLS12381Fp2::conjugate(a.1),c1),BLS12381Fp2::mul(BLS12381Fp2::conjugate(a.2),c2))
  }
  fn frobenius2(a: Fp6)->Fp6 {
    let c1=BLS12381Fp2::from_raw([40208700423117144062,1090729930754194880553482,935165333275649015785787,449093419881670206667369,0,0,0,0,0,0]);
    let c2=BLS12381Fp2::from_raw([1208880566601148425874092,74236587323667298078537,630390490224069609072997,1114520032958814913669645,1873798617647539865,0,0,0,0,0]);
    (a.0,BLS12381Fp2::mul(a.1,c1),BLS12381Fp2::mul(a.2,c2))
  }
  fn frobenius3(a: Fp6)->Fp6 {
    let c1=BLS12381Fp2::from_raw([0,0,0,0,0,1,0,0,0,0]);
    let c2=BLS12381Fp2::from_raw([1208920775301571543018154,1164966518077862178632019,356630003885089450152608,354687633225855945630839,1873798617647539866,0,0,0,0,0]);
    (BLS12381Fp2::conjugate(a.0),BLS12381Fp2::mul(BLS12381Fp2::conjugate(a.1),c1),BLS12381Fp2::mul(BLS12381Fp2::conjugate(a.2),c2))
  }
}
⟧

def program : Modules.Program BLS12381.F := (dependencies.append declarations).toField BLS12381.F
end Aiur.Library.Field.BLS12381.Pairing.Fp6
