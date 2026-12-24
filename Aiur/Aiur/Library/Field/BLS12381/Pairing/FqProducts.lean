import Aiur.Library.Field.BLS12381.Fq

/-! Canonical reductions of two base-field products. The added p² keeps the
integer numerator nonnegative for subtraction. Five radix-2^80 quotient limbs
cover its bound below 3p. Biased carries have a separate 86-bit range.

Each integer coefficient has at most twenty products of 80-bit limbs plus one
remainder limb. If the incoming signed carry has absolute value at most
`24*(radix-1)`, so does the outgoing one: the numerator is at most
`20*(radix-1)^2 + 25*(radix-1)`, below `24*radix*(radix-1)`. -/
namespace Aiur.Library.Field.BLS12381.Pairing.FqProducts
open Aiur

def radix : Nat := 2^80

theorem coefficient_bound : 128 * radix^2 + 128 * radix < BLS12381.modulus := by decide
theorem paired_coefficient_bound :
    128 * radix^3 + 128 * radix^2 + 128 * radix < BLS12381.modulus := by decide

theorem quotient_capacity : 3 * Fq.modulus < radix^5 := by decide
theorem carry_margin : 24 * radix < 32 * radix ∧ 32 * radix + 24 * radix < 64 * radix := by decide

def dependencies : Modules.Program Nat := Fq.dependencies.append Fq.declarations

def declarations : Modules.Program Nat := aiur_library% dependencies ⟦
module BLS12381FqProducts {
  type Fq = BLS12381Fq::Fq;
  const RADIX:Field=1208925819614629174706176;
  const BIAS:Field=38685626227668133590597632;
  const PAIR_RADIX:Field=1461501637330902918203684832716283019655932542976;
  const PAIR_CORRECTION:Field=56539106072908298546665520023773392506479484699981121033663730307773235200;
  fn range86(value:Field)->() {
    let raw=hint::<[Field;6]>("bls12_381.pairing.u16_86",value);
    let low=BLS12381Fq::checked_pack80_u16([raw[0],raw[1],raw[2],raw[3],raw[4]]);
    BLS12381Fq::byte(raw[5]);BLS12381Fq::byte(4*raw[5]);
    assert_eq!(low+RADIX*raw[5],value,"Fq product carry range");
    ()
  }
  fn reduce(a:Fq,b:Fq,c:Fq,d:Fq,subtract:Field)->Fq {
    assert_eq!(subtract*(subtract-1),0,"Fq product sign");
    let x=BLS12381Fq::to_limbs(a);let y=BLS12381Fq::to_limbs(b);
    let z=BLS12381Fq::to_limbs(c);let w=BLS12381Fq::to_limbs(d);
    let (raw,quotient,carry)=hint::<([Field;5],[Field;5],[Field;4])>("bls12_381.pairing.fq_products_pairs",(x,y,z,w,subtract));
    let result=BLS12381Fq::from_limbs(raw);
    BLS12381Fq::bound(quotient);
    range86(carry[0]);range86(carry[1]);range86(carry[2]);range86(carry[3]);
    assert_eq!(((x[0]*y[0]) + (1-2*subtract)*(z[0]*w[0]) + 1461489440955752832097852958898600911726659604025 - (quotient[0]*1208920775301571543018155) - raw[0]) + RADIX*((x[0]*y[1] + x[1]*y[0]) + (1-2*subtract)*(z[0]*w[1] + z[1]*w[0]) + 2816704452470122811512474215563656373776762609890 - (quotient[0]*1164966518077862178632019 + quotient[1]*1208920775301571543018155) - raw[1]) + BIAS + PAIR_CORRECTION,PAIR_RADIX*carry[0],"Fq product pair 0");
    assert_eq!(((x[0]*y[2] + x[1]*y[1] + x[2]*y[0]) + (1-2*subtract)*(z[0]*w[2] + z[1]*w[1] + z[2]*w[0]) + 2219421829827587605417760413395563194157541212841 - (quotient[0]*356630003885089450152608 + quotient[1]*1164966518077862178632019 + quotient[2]*1208920775301571543018155) - raw[2]) + RADIX*((x[0]*y[3] + x[1]*y[2] + x[2]*y[1] + x[3]*y[0]) + (1-2*subtract)*(z[0]*w[3] + z[1]*w[2] + z[2]*w[1] + z[3]*w[0]) + 1688502524834776669205254643798310961527460075194 - (quotient[0]*354687633225855945630839 + quotient[1]*356630003885089450152608 + quotient[2]*1164966518077862178632019 + quotient[3]*1208920775301571543018155) - raw[3]) + carry[0] + PAIR_CORRECTION,PAIR_RADIX*carry[1],"Fq product pair 1");
    assert_eq!(((x[0]*y[4] + x[1]*y[3] + x[2]*y[2] + x[3]*y[1] + x[4]*y[0]) + (1-2*subtract)*(z[0]*w[4] + z[1]*w[3] + z[2]*w[2] + z[3]*w[1] + z[4]*w[0]) + 953587924388040648079504285215158770461136204006 - (quotient[0]*1873798617647539866 + quotient[1]*354687633225855945630839 + quotient[2]*356630003885089450152608 + quotient[3]*1164966518077862178632019 + quotient[4]*1208920775301571543018155) - raw[4]) + RADIX*((x[1]*y[4] + x[2]*y[3] + x[3]*y[2] + x[4]*y[1]) + (1-2*subtract)*(z[1]*w[4] + z[2]*w[3] + z[3]*w[2] + z[4]*w[1]) + 252988869855962735603216664802168906536055295132 - (quotient[1]*1873798617647539866 + quotient[2]*354687633225855945630839 + quotient[3]*356630003885089450152608 + quotient[4]*1164966518077862178632019)) + carry[1] + PAIR_CORRECTION,PAIR_RADIX*carry[2],"Fq product pair 2");
    assert_eq!(((x[2]*y[4] + x[3]*y[3] + x[4]*y[2]) + (1-2*subtract)*(z[2]*w[4] + z[3]*w[3] + z[4]*w[2]) + 125804653668975893595335950760197088312595584977 - (quotient[2]*1873798617647539866 + quotient[3]*354687633225855945630839 + quotient[4]*356630003885089450152608)) + RADIX*((x[3]*y[4] + x[4]*y[3]) + (1-2*subtract)*(z[3]*w[4] + z[4]*w[3]) + 1329226393670573004110442435037519543055148 - (quotient[3]*1873798617647539866 + quotient[4]*354687633225855945630839)) + carry[2] + PAIR_CORRECTION,PAIR_RADIX*carry[3],"Fq product pair 3");
    assert_eq!(((x[4]*y[4]) + (1-2*subtract)*(z[4]*w[4]) + 3511121259497831300145638522059297956 - (quotient[4]*1873798617647539866)) + RADIX*((0) + (1-2*subtract)*(0) + 0 - (0)) + carry[3] + PAIR_CORRECTION,PAIR_RADIX*BIAS,"Fq product pair 4");
    result
  }
  inline fn sum(a:Fq,b:Fq,c:Fq,d:Fq)->Fq { reduce(a,b,c,d,0) }
  inline fn difference(a:Fq,b:Fq,c:Fq,d:Fq)->Fq { reduce(a,b,c,d,1) }
}
⟧

def program : Modules.Program BLS12381.F := (dependencies.append declarations).toField BLS12381.F
end Aiur.Library.Field.BLS12381.Pairing.FqProducts
