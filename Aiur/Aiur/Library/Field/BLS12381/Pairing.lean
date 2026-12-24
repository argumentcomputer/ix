import Aiur.Library.Field.BLS12381.Pairing.Fp12
import Aiur.Library.Field.BLS12381.G1Encoding

/-! Two-pair BLS12-381 product checks against trusted fixed G2 operands.
Prepared lines are immutable compiler tables. Their generator validates the
anchors and their subgroup membership; they are not witness advice.

The Miller loop runs over the magnitude of the negative curve parameter and
conjugates its result. `check` requires both G1 operands in the prime-order
subgroup; `check_chunks` decodes them with that check. -/
namespace Aiur.Library.Field.BLS12381.Pairing
open Aiur

def dependencies : Modules.Program Nat :=
  Fp12.dependencies.append Fp12.declarations |>.append Library.List.declarations
    |>.append FqRelation.declarations |>.append G1.declarations |>.append G1Encoding.declarations

/-- One row per doubling and per addition of the Miller loop. -/
def lineRows : Nat := 68

private def implementation : Modules.Program Nat := aiur_library% dependencies ⟦
module BLS12381Pairing {
  type Point = BLS12381G1::Point;
  type Fp12 = BLS12381Fp12::Fp12;
  table line_inputs: (Field,) {}
  table line_outputs: [Field; 63] {}
  map line(index: Field)->[Field;63] = line_inputs => line_outputs;
  fn ell(accumulator: Fp12,point: Point,active: Field,coefficients: [Field;30])->Fp12 {
    match active {
      0 => accumulator,
      1 => {
        let p=BLS12381G1::coordinates(point);
        match p.2 {
          1 => accumulator,
          0 => {
            let c0=BLS12381Fp2::from_raw([coefficients[0],coefficients[1],coefficients[2],coefficients[3],coefficients[4],coefficients[5],coefficients[6],coefficients[7],coefficients[8],coefficients[9]]);
            let c1=BLS12381Fp2::from_raw([coefficients[10],coefficients[11],coefficients[12],coefficients[13],coefficients[14],coefficients[15],coefficients[16],coefficients[17],coefficients[18],coefficients[19]]);
            let c2=BLS12381Fp2::from_raw([coefficients[20],coefficients[21],coefficients[22],coefficients[23],coefficients[24],coefficients[25],coefficients[26],coefficients[27],coefficients[28],coefficients[29]]);
            BLS12381Fp12::mul_014(accumulator,c0,BLS12381Fp2::mul_fp(c1,p.0),BLS12381Fp2::mul_fp(c2,p.1))
          },
        }
      },
    }
  }
  fn miller_step(index: Field,accumulator: Fp12,a: Point,b: Point)->Fp12 {
    match index {
      68 => accumulator,
      _ => {
        let row=line(index);
        let square=match row[0] {0 => accumulator,1 => BLS12381Fp12::square(accumulator)};
        let first=ell(square,a,row[1],[row[3],row[4],row[5],row[6],row[7],row[8],row[9],row[10],row[11],row[12],row[13],row[14],row[15],row[16],row[17],row[18],row[19],row[20],row[21],row[22],row[23],row[24],row[25],row[26],row[27],row[28],row[29],row[30],row[31],row[32]]);
        let second=ell(first,b,row[2],[row[33],row[34],row[35],row[36],row[37],row[38],row[39],row[40],row[41],row[42],row[43],row[44],row[45],row[46],row[47],row[48],row[49],row[50],row[51],row[52],row[53],row[54],row[55],row[56],row[57],row[58],row[59],row[60],row[61],row[62]]);
        miller_step(index+1,second,a,b)
      },
    }
  }
  fn miller(a: Point,b: Point)->Fp12 { BLS12381Fp12::conjugate(miller_step(0,BLS12381Fp12::ONE,a,b)) }
  fn check(a: Point,b: Point)->() { BLS12381Fp12::assert_one(BLS12381Fp12::final_exponentiation(miller(a,b))) }
  fn check_chunks(chunks:[Field;6])->() {
    let points=BLS12381G1Encoding::from_chunks(chunks);
    check(points.0,points.1)
  }
}
⟧

/-- The table must be derived from the independently authenticated G2 anchors.
All entries become part of the compiler artifact and its verifying key. -/
def declarations (lines : List (List Nat)) : Except String (Modules.Program Nat) := do
  unless lines.length == lineRows && lines.all (·.length == 63) do
    throw "BLS12-381 prepared lines require 68 rows of 63 fields"
  return { implementation with modules := implementation.modules.map fun m =>
      {m with body := match m.body with
        | .definitions d => .definitions {d with program.tables := [
            ⟨"line_inputs", .tuple [.field], (List.range lineRows).map fun n => .tuple [.literal n]⟩,
            ⟨"line_outputs", .array .field 63, lines.map fun row => .array (row.map fun n => .literal n)⟩]}
        | body => body} }

def signature : Modules.Program Nat := implementation

def program (lines : List (List Nat)) : Except String (Modules.Program BLS12381.F) := do
  return (dependencies.append (← declarations lines)).toField BLS12381.F
end Aiur.Library.Field.BLS12381.Pairing
