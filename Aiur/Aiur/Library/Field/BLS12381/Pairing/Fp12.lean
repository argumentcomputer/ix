import Aiur.Library.Field.BLS12381.Pairing.Fp6

/-! Fq12 = Fq6[w]/(w²-v), including sparse Miller-line multiplication for the
M-type twist and cyclotomic squaring. Cyclotomic operations require the easy
final-exponentiation part's output; conjugation is an inverse only in that subgroup. -/
namespace Aiur.Library.Field.BLS12381.Pairing.Fp12
open Aiur

def dependencies : Modules.Program Nat := Fp6.dependencies.append Fp6.declarations

/-- The hard exponent chain computes this multiple of the normalized final
exponent `(p⁴-p²+1)/r`, an invertible scalar on the prime-order target group. -/
def finalScale : Nat := 3

theorem finalScale_coprime_order : Nat.Coprime finalScale BLS12381.modulus := by decide

private def implementation : Modules.Program Nat := aiur_library% dependencies ⟦
module BLS12381Fp12 {
  type Fp2 = BLS12381Fp2::Fp2;
  type Fp6 = BLS12381Fp6::Fp6;
  opaque type Fp12 = (Fp6,Fp6);
  const ZERO: Fp12 = (BLS12381Fp6::ZERO,BLS12381Fp6::ZERO);
  const ONE: Fp12 = (BLS12381Fp6::ONE,BLS12381Fp6::ZERO);
  table x_inputs: (Field,) {}
  table x_outputs: Field {}
  map x_bit(index: Field)->Field = x_inputs => x_outputs;
  inline fn make(a: Fp6,b: Fp6)->Fp12 { (a,b) }
  inline fn coefficients(a: Fp12)->(Fp6,Fp6) { a }
  fn from_raw(a: [Field; 60])->Fp12 { (BLS12381Fp6::from_raw([a[0],a[1],a[2],a[3],a[4],a[5],a[6],a[7],a[8],a[9],a[10],a[11],a[12],a[13],a[14],a[15],a[16],a[17],a[18],a[19],a[20],a[21],a[22],a[23],a[24],a[25],a[26],a[27],a[28],a[29]]),BLS12381Fp6::from_raw([a[30],a[31],a[32],a[33],a[34],a[35],a[36],a[37],a[38],a[39],a[40],a[41],a[42],a[43],a[44],a[45],a[46],a[47],a[48],a[49],a[50],a[51],a[52],a[53],a[54],a[55],a[56],a[57],a[58],a[59]])) }
  inline fn to_raw(a: Fp12)->[Field; 60] { let x=BLS12381Fp6::to_raw(a.0); let y=BLS12381Fp6::to_raw(a.1); [x[0],x[1],x[2],x[3],x[4],x[5],x[6],x[7],x[8],x[9],x[10],x[11],x[12],x[13],x[14],x[15],x[16],x[17],x[18],x[19],x[20],x[21],x[22],x[23],x[24],x[25],x[26],x[27],x[28],x[29],y[0],y[1],y[2],y[3],y[4],y[5],y[6],y[7],y[8],y[9],y[10],y[11],y[12],y[13],y[14],y[15],y[16],y[17],y[18],y[19],y[20],y[21],y[22],y[23],y[24],y[25],y[26],y[27],y[28],y[29]] }
  fn add(a: Fp12,b: Fp12)->Fp12 { (BLS12381Fp6::add(a.0,b.0),BLS12381Fp6::add(a.1,b.1)) }
  fn sub(a: Fp12,b: Fp12)->Fp12 { (BLS12381Fp6::sub(a.0,b.0),BLS12381Fp6::sub(a.1,b.1)) }
  fn conjugate(a: Fp12)->Fp12 { (a.0,BLS12381Fp6::neg(a.1)) }
  fn mul(a: Fp12,b: Fp12)->Fp12 {
    let aa=BLS12381Fp6::mul(a.0,b.0); let bb=BLS12381Fp6::mul(a.1,b.1);
    let cross=BLS12381Fp6::mul(BLS12381Fp6::add(a.0,a.1),BLS12381Fp6::add(b.0,b.1));
    (BLS12381Fp6::add(aa,BLS12381Fp6::mul_v(bb)),BLS12381Fp6::sub(BLS12381Fp6::sub(cross,aa),bb))
  }
  fn square(a: Fp12)->Fp12 {
    let ab=BLS12381Fp6::mul(a.0,a.1);
    let sum=BLS12381Fp6::mul(BLS12381Fp6::add(a.0,a.1),BLS12381Fp6::add(a.0,BLS12381Fp6::mul_v(a.1)));
    (BLS12381Fp6::sub(BLS12381Fp6::sub(sum,ab),BLS12381Fp6::mul_v(ab)),BLS12381Fp6::add(ab,ab))
  }
  fn inverse(a: Fp12)->Fp12 {
    let norm=BLS12381Fp6::sub(BLS12381Fp6::square(a.0),BLS12381Fp6::mul_v(BLS12381Fp6::square(a.1)));
    let inverse=BLS12381Fp6::inverse(norm);
    (BLS12381Fp6::mul(a.0,inverse),BLS12381Fp6::neg(BLS12381Fp6::mul(a.1,inverse)))
  }
  fn mul_014(a: Fp12,c0: Fp2,c1: Fp2,c4: Fp2)->Fp12 {
    let aa=BLS12381Fp6::mul_01(a.0,c0,c1);
    let bb=BLS12381Fp6::mul_1(a.1,c4);
    let cross=BLS12381Fp6::mul_01(BLS12381Fp6::add(a.0,a.1),c0,BLS12381Fp2::add(c1,c4));
    (BLS12381Fp6::add(aa,BLS12381Fp6::mul_v(bb)),BLS12381Fp6::sub(BLS12381Fp6::sub(cross,aa),bb))
  }
  fn cyclotomic_pair(a: Fp2,b: Fp2)->(Fp2,Fp2) {
    let product=BLS12381Fp2::mul(a,b);
    let square=BLS12381Fp2::sub(BLS12381Fp2::sub(BLS12381Fp2::mul(BLS12381Fp2::add(a,b),BLS12381Fp2::add(a,BLS12381Fp2::mul_xi(b))),product),BLS12381Fp2::mul_xi(product));
    (square,BLS12381Fp2::add(product,product))
  }
  fn adjust_minus(t: Fp2,z: Fp2)->Fp2 { let d=BLS12381Fp2::sub(t,z); BLS12381Fp2::add(BLS12381Fp2::add(d,d),t) }
  fn adjust_plus(t: Fp2,z: Fp2)->Fp2 { let d=BLS12381Fp2::add(t,z); BLS12381Fp2::add(BLS12381Fp2::add(d,d),t) }
  fn cyclotomic_square(a: Fp12)->Fp12 {
    let x=BLS12381Fp6::coefficients(a.0); let y=BLS12381Fp6::coefficients(a.1);
    let t01=cyclotomic_pair(x.0,y.1);
    let t23=cyclotomic_pair(y.0,x.2);
    let t45=cyclotomic_pair(x.1,y.2);
    (BLS12381Fp6::make(adjust_minus(t01.0,x.0),adjust_minus(t23.0,x.1),adjust_minus(t45.0,x.2)),
     BLS12381Fp6::make(adjust_plus(BLS12381Fp2::mul_xi(t45.1),y.0),adjust_plus(t01.1,y.1),adjust_plus(t23.1,y.2)))
  }
  fn frobenius1(a: Fp12)->Fp12 {
    let coefficient=BLS12381Fp2::from_raw([610320689899427919519672,626796856231519395341287,18838502458465299219415,917056729780059524501462,1802798568193066599,598600085402143623498483,538169661846342783290732,337791501426624150933193,646556723060425595835553,71000049454473266]);
    (BLS12381Fp6::frobenius1(a.0),BLS12381Fp6::mul_fp2(BLS12381Fp6::frobenius1(a.1),coefficient))
  }
  fn frobenius2(a: Fp12)->Fp12 {
    let coefficient=BLS12381Fp2::from_raw([40208700423117144063,1090729930754194880553482,935165333275649015785787,449093419881670206667369,0,0,0,0,0,0]);
    (BLS12381Fp6::frobenius2(a.0),BLS12381Fp6::mul_fp2(BLS12381Fp6::frobenius2(a.1),coefficient))
  }
  fn frobenius3(a: Fp12)->Fp12 {
    let coefficient=BLS12381Fp2::from_raw([1180793521164613410610850,1162268553986788987715175,1123207308717700823999625,1071567060289263639272509,1392179521213474446,28127254136958132407305,2697964091073190916844,442348514782017800859159,492046392551221481064505,481619096434065419]);
    (BLS12381Fp6::frobenius3(a.0),BLS12381Fp6::mul_fp2(BLS12381Fp6::frobenius3(a.1),coefficient))
  }
  fn easy_final(a: Fp12)->Fp12 {
    let first=mul(conjugate(a),inverse(a));
    mul(frobenius2(first),first)
  }
  fn exp_x_loop(a: Fp12,index: Field,accumulator: Fp12)->Fp12 {
    match index {
      64 => accumulator,
      _ => {
        let square=cyclotomic_square(accumulator);
        let next=match x_bit(index) { 0 => square, 1 => mul(square,a) };
        exp_x_loop(a,index+1,next)
      },
    }
  }
  fn exp_x(a: Fp12)->Fp12 { conjugate(exp_x_loop(a,1,a)) }
  fn hard_final(r: Fp12)->Fp12 {
    let y0=cyclotomic_square(r);
    let y1=mul(exp_x(r),conjugate(r));
    let y2=exp_x(y1);
    let y1=mul(conjugate(y1),y2);
    let y2=exp_x(y1);
    let y1=mul(frobenius1(y1),y2);
    let r=mul(r,y0);
    let y0=exp_x(y1);
    let y2=exp_x(y0);
    let y0=frobenius2(y1);
    let y1=mul(mul(conjugate(y1),y2),y0);
    mul(r,y1)
  }
  fn final_exponentiation(a: Fp12)->Fp12 { hard_final(easy_final(a)) }
  fn assert_one(a: Fp12)->() {
    let raw=to_raw(a);
    assert_eq!(raw[0],1,"Fp12 identity");
    assert_eq!(raw[1],0,"Fp12 identity");
    assert_eq!(raw[2],0,"Fp12 identity");
    assert_eq!(raw[3],0,"Fp12 identity");
    assert_eq!(raw[4],0,"Fp12 identity");
    assert_eq!(raw[5],0,"Fp12 identity");
    assert_eq!(raw[6],0,"Fp12 identity");
    assert_eq!(raw[7],0,"Fp12 identity");
    assert_eq!(raw[8],0,"Fp12 identity");
    assert_eq!(raw[9],0,"Fp12 identity");
    assert_eq!(raw[10],0,"Fp12 identity");
    assert_eq!(raw[11],0,"Fp12 identity");
    assert_eq!(raw[12],0,"Fp12 identity");
    assert_eq!(raw[13],0,"Fp12 identity");
    assert_eq!(raw[14],0,"Fp12 identity");
    assert_eq!(raw[15],0,"Fp12 identity");
    assert_eq!(raw[16],0,"Fp12 identity");
    assert_eq!(raw[17],0,"Fp12 identity");
    assert_eq!(raw[18],0,"Fp12 identity");
    assert_eq!(raw[19],0,"Fp12 identity");
    assert_eq!(raw[20],0,"Fp12 identity");
    assert_eq!(raw[21],0,"Fp12 identity");
    assert_eq!(raw[22],0,"Fp12 identity");
    assert_eq!(raw[23],0,"Fp12 identity");
    assert_eq!(raw[24],0,"Fp12 identity");
    assert_eq!(raw[25],0,"Fp12 identity");
    assert_eq!(raw[26],0,"Fp12 identity");
    assert_eq!(raw[27],0,"Fp12 identity");
    assert_eq!(raw[28],0,"Fp12 identity");
    assert_eq!(raw[29],0,"Fp12 identity");
    assert_eq!(raw[30],0,"Fp12 identity");
    assert_eq!(raw[31],0,"Fp12 identity");
    assert_eq!(raw[32],0,"Fp12 identity");
    assert_eq!(raw[33],0,"Fp12 identity");
    assert_eq!(raw[34],0,"Fp12 identity");
    assert_eq!(raw[35],0,"Fp12 identity");
    assert_eq!(raw[36],0,"Fp12 identity");
    assert_eq!(raw[37],0,"Fp12 identity");
    assert_eq!(raw[38],0,"Fp12 identity");
    assert_eq!(raw[39],0,"Fp12 identity");
    assert_eq!(raw[40],0,"Fp12 identity");
    assert_eq!(raw[41],0,"Fp12 identity");
    assert_eq!(raw[42],0,"Fp12 identity");
    assert_eq!(raw[43],0,"Fp12 identity");
    assert_eq!(raw[44],0,"Fp12 identity");
    assert_eq!(raw[45],0,"Fp12 identity");
    assert_eq!(raw[46],0,"Fp12 identity");
    assert_eq!(raw[47],0,"Fp12 identity");
    assert_eq!(raw[48],0,"Fp12 identity");
    assert_eq!(raw[49],0,"Fp12 identity");
    assert_eq!(raw[50],0,"Fp12 identity");
    assert_eq!(raw[51],0,"Fp12 identity");
    assert_eq!(raw[52],0,"Fp12 identity");
    assert_eq!(raw[53],0,"Fp12 identity");
    assert_eq!(raw[54],0,"Fp12 identity");
    assert_eq!(raw[55],0,"Fp12 identity");
    assert_eq!(raw[56],0,"Fp12 identity");
    assert_eq!(raw[57],0,"Fp12 identity");
    assert_eq!(raw[58],0,"Fp12 identity");
    assert_eq!(raw[59],0,"Fp12 identity");
    ()
  }
}
⟧

/-- The magnitude of the negative BLS12-381 parameter x=-0xd201000000010000, most significant bit first. -/
def xBits : List Nat := [1,1,0,1,0,0,1,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]

def declarations : Modules.Program Nat :=
  { implementation with modules := implementation.modules.map fun m =>
      {m with body := match m.body with
        | .definitions d => .definitions {d with program.tables := [
            ⟨"x_inputs", .tuple [.field], (List.range 64).map fun n => .tuple [.literal n]⟩,
            ⟨"x_outputs", .field, xBits.map fun n => .literal n⟩]}
        | body => body} }

def program : Modules.Program BLS12381.F := (dependencies.append declarations).toField BLS12381.F
end Aiur.Library.Field.BLS12381.Pairing.Fp12
