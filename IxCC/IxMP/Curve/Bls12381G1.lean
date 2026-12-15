import IxMP.Field.Bls12381Fq

/-!
# Certified Constant-Time BLS12-381 `G1` and `G2` (`IxMP.Curve.Bls12381G1`)

Complete homogeneous projective elliptic curve group operations for BLS12-381 using
Renes-Costello-Batina (2015) Algorithms 7 & 9 (exception-free for all inputs, including
`O + Q`, `P + O`, `P + P`, and `P + (-P)`):
- `G1Proj`: `E(Fq): y² = x³ + 4` (`b = 4`, `b3 = 12`) in Montgomery `Fq` coordinates.
- `G2Proj`: `E'(Fq2): y² = x³ + 4(1 + u)` (`b' = 4 + 4u`, `b3' = 12 + 12u`) in `Fq2` coordinates.
- Branchless constant-time 256-bit scalar multiplication `scalarMul` via `ctSelect`.
- Official IETF / Zcash BLS12-381 `G1` and `G2` subgroup generators and subgroup order `r`.
-/

set_option autoImplicit false

namespace IxMP.Curve.Bls12381

open IxMP.Fixed
open IxMP.Field.Bls12381

/-- Constant `2` in Montgomery `Fq` form. -/
def b2Fq : U384 := Fq.add Fq.one Fq.one

/-- Curve constant `b = 4` for BLS12-381 `G1` in Montgomery `Fq` form. -/
def b4Fq : U384 := Fq.add b2Fq b2Fq

/-- Curve constant `3b = 12` for RCB15 `G1` formulas in Montgomery `Fq` form. -/
def b12Fq : U384 := Fq.add (Fq.add b4Fq b4Fq) b4Fq

/-- Curve constant `b' = 4(1 + u)` for BLS12-381 `G2`. -/
def b4G2 : Fq2 := ⟨b4Fq, b4Fq⟩

/-- Curve constant `3b' = 12(1 + u)` for RCB15 `G2` formulas. -/
def b12G2 : Fq2 := ⟨b12Fq, b12Fq⟩

/-- BLS12-381 prime subgroup order `r` (255 bits). -/
def subgroupOrderR : U256 :=
  ⟨0xffffffff00000001, 0x53bda402fffe5bfe, 0x3339d80809a1d805, 0x73eda753299d7d48⟩

/-- Extract bit `i` (`0 ≤ i < 256`) of `k : U256` as a `Bool`. -/
@[inline] def u256Bit (k : U256) (i : Nat) : Bool :=
  let limb :=
    if i < 64 then k.l0
    else if i < 128 then k.l1
    else if i < 192 then k.l2
    else k.l3
  let shift : UInt64 := UInt64.ofNat (i % 64)
  ((limb >>> shift) &&& 1) == 1

/-- Branchless constant-time selection on `Fq2`. -/
@[inline] def fq2CtSelect (mask : UInt64) (a b : Fq2) : Fq2 :=
  ⟨U384.ctSelect mask a.c0 b.c0, U384.ctSelect mask a.c1 b.c1⟩

/-! ## BLS12-381 `G1` (`E(Fq): y² = x³ + 4`) in Homogeneous Projective Coordinates -/

/-- Homogeneous projective point `(x : y : z)` on `E(Fq): y² z = x³ + 4 z³`
with Montgomery `Fq` coordinates. The point at infinity is `(0 : 1 : 0)`. -/
structure G1Proj where
  x : U384
  y : U384
  z : U384
  deriving Repr, DecidableEq, BEq

namespace G1Proj

/-- All three coordinates reduced modulo `Fq.p`. -/
def Canonical (P : G1Proj) : Prop :=
  Fq.Canonical P.x ∧ Fq.Canonical P.y ∧ Fq.Canonical P.z

/-- Projective curve membership `y² · z ≡ x³ + 4 · z³ (mod p)` together with canonicality. -/
def onCurve (P : G1Proj) : Prop :=
  P.Canonical ∧
  (Fq.toVal P.y * Fq.toVal P.y * Fq.toVal P.z) % Fq.pNat =
    (Fq.toVal P.x * Fq.toVal P.x * Fq.toVal P.x +
      4 * Fq.toVal P.z * Fq.toVal P.z * Fq.toVal P.z) % Fq.pNat

/-- Homogeneous projective equivalence relation on `G1Proj`. -/
def ProjEq (P Q : G1Proj) : Prop :=
  (Fq.toVal P.x * Fq.toVal Q.z) % Fq.pNat = (Fq.toVal Q.x * Fq.toVal P.z) % Fq.pNat ∧
  (Fq.toVal P.y * Fq.toVal Q.z) % Fq.pNat = (Fq.toVal Q.y * Fq.toVal P.z) % Fq.pNat ∧
  (Fq.toVal P.x * Fq.toVal Q.y) % Fq.pNat = (Fq.toVal Q.x * Fq.toVal P.y) % Fq.pNat

/-- Point at infinity `(0 : 1 : 0)`. -/
def zero : G1Proj := ⟨Fq.zero, Fq.one, Fq.zero⟩

/-- Point negation `-(x : y : z) = (x : -y : z)`. -/
@[inline] def neg (P : G1Proj) : G1Proj := ⟨P.x, Fq.neg P.y, P.z⟩

/-- Branchless constant-time selection: returns `a` when `mask = ctAllOnes` and `b` when `0`. -/
@[inline] def ctSelect (mask : UInt64) (a b : G1Proj) : G1Proj :=
  ⟨U384.ctSelect mask a.x b.x, U384.ctSelect mask a.y b.y, U384.ctSelect mask a.z b.z⟩

/-- Renes-Costello-Batina (2015) Algorithm 7 complete addition formula for `a = 0, b = 4, b3 = 12`.
Exception-free for all inputs including `O + Q`, `P + O`, `P + P`, and `P + (-P)`. -/
def add (P Q : G1Proj) : G1Proj :=
  let t0 := Fq.mul P.x Q.x
  let t1 := Fq.mul P.y Q.y
  let t2 := Fq.mul P.z Q.z
  let t3 := Fq.sub (Fq.mul (Fq.add P.x P.y) (Fq.add Q.x Q.y)) (Fq.add t0 t1)
  let t4 := Fq.sub (Fq.mul (Fq.add P.y P.z) (Fq.add Q.y Q.z)) (Fq.add t1 t2)
  let y3 := Fq.sub (Fq.mul (Fq.add P.x P.z) (Fq.add Q.x Q.z)) (Fq.add t0 t2)
  let t0 := Fq.add (Fq.add t0 t0) t0
  let t2 := Fq.mul b12Fq t2
  let z3 := Fq.add t1 t2
  let t1 := Fq.sub t1 t2
  let y3 := Fq.mul b12Fq y3
  let x3 := Fq.sub (Fq.mul t3 t1) (Fq.mul t4 y3)
  let y3 := Fq.add (Fq.mul t1 z3) (Fq.mul y3 t0)
  let z3 := Fq.add (Fq.mul z3 t4) (Fq.mul t0 t3)
  ⟨x3, y3, z3⟩

/-- Renes-Costello-Batina (2015) Algorithm 9 complete doubling formula for `a = 0, b3 = 12`.
Exception-free for all inputs including `P = O`. -/
def double (P : G1Proj) : G1Proj :=
  let t0 := Fq.sqr P.y
  let z3 := Fq.add t0 t0
  let z3 := Fq.add z3 z3
  let z3 := Fq.add z3 z3
  let t1 := Fq.mul P.y P.z
  let t2 := Fq.mul b12Fq (Fq.sqr P.z)
  let x3 := Fq.mul t2 z3
  let y3 := Fq.add t0 t2
  let z3 := Fq.mul t1 z3
  let t2 := Fq.add (Fq.add t2 t2) t2
  let t0 := Fq.sub t0 t2
  let y3 := Fq.add x3 (Fq.mul t0 y3)
  let t1 := Fq.mul P.x P.y
  let x3 := Fq.mul t0 t1
  let x3 := Fq.add x3 x3
  ⟨x3, y3, z3⟩

/-- Executable projective equivalence check without field inversion. -/
def eq (P Q : G1Proj) : Bool :=
  if P.z == Fq.zero then
    Q.z == Fq.zero
  else if Q.z == Fq.zero then
    false
  else
    Fq.mul P.x Q.z == Fq.mul Q.x P.z &&
    Fq.mul P.y Q.z == Fq.mul Q.y P.z

/-- Constant-time MSB-to-LSB double-and-add loop for `scalarMul`. -/
def scalarMulLoop (k : U256) (P acc : G1Proj) : Nat → G1Proj
  | 0 => acc
  | n + 1 =>
    let dbl := double acc
    let sum := add dbl P
    let mask := ctMask (u256Bit k n)
    scalarMulLoop k P (ctSelect mask sum dbl) n

/-- Branchless constant-time 256-bit scalar multiplication `[k] P` on `G1`. -/
def scalarMul (k : U256) (P : G1Proj) : G1Proj :=
  scalarMulLoop k P zero 256

end G1Proj

/-- Official IETF / Zcash BLS12-381 `G1` generator in Montgomery projective form. -/
def g1Generator : G1Proj :=
  let xStd : U384 :=
    ⟨0xfb3af00adb22c6bb, 0x6c55e83ff97a1aef, 0xa14e3a3f171bac58,
     0xc3688c4f9774b905, 0x2695638c4fa9ac0f, 0x17f1d3a73197d794⟩
  let yStd : U384 :=
    ⟨0x0caa232946c5e7e1, 0xd03cc744a2888ae4, 0x00db18cb2c04b3ed,
     0xfcf5e095d5d00af6, 0xa09e30ed741d8ae4, 0x08b3f481e3aaa0f1⟩
  ⟨Fq.toMont xStd, Fq.toMont yStd, Fq.one⟩

/-! ## BLS12-381 `G2` (`E'(Fq2): y² = x³ + 4(1 + u)`) in Homogeneous Projective Coordinates -/

/-- Homogeneous projective point `(x : y : z)` on `E'(Fq2): y² z = x³ + 4(1 + u) z³`.
The point at infinity is `(0 : 1 : 0)`. -/
structure G2Proj where
  x : Fq2
  y : Fq2
  z : Fq2
  deriving Repr, DecidableEq, BEq

namespace G2Proj

/-- All six `Fq` coordinates reduced modulo `Fq.p`. -/
def Canonical (P : G2Proj) : Prop :=
  Fq2.Canonical P.x ∧ Fq2.Canonical P.y ∧ Fq2.Canonical P.z

/-- Projective curve membership `y² · z = x³ + 4(1 + u) · z³` in `Fq2` with canonicality. -/
def onCurve (P : G2Proj) : Prop :=
  P.Canonical ∧
  Fq2.mul (Fq2.sqr P.y) P.z =
    Fq2.add (Fq2.mul (Fq2.sqr P.x) P.x) (Fq2.mul b4G2 (Fq2.mul (Fq2.sqr P.z) P.z))

/-- Homogeneous projective equivalence relation on `G2Proj`. -/
def ProjEq (P Q : G2Proj) : Prop :=
  Fq2.mul P.x Q.z = Fq2.mul Q.x P.z ∧
  Fq2.mul P.y Q.z = Fq2.mul Q.y P.z ∧
  Fq2.mul P.x Q.y = Fq2.mul Q.x P.y

/-- Point at infinity `(0 : 1 : 0)`. -/
def zero : G2Proj := ⟨Fq2.zero, Fq2.one, Fq2.zero⟩

/-- Point negation `-(x : y : z) = (x : -y : z)`. -/
@[inline] def neg (P : G2Proj) : G2Proj := ⟨P.x, Fq2.neg P.y, P.z⟩

/-- Branchless constant-time selection on `G2Proj`. -/
@[inline] def ctSelect (mask : UInt64) (a b : G2Proj) : G2Proj :=
  ⟨fq2CtSelect mask a.x b.x, fq2CtSelect mask a.y b.y, fq2CtSelect mask a.z b.z⟩

/-- Renes-Costello-Batina (2015) Algorithm 7 complete addition formula over `Fq2`
with `a = 0`, `b3' = 12(1 + u)`. -/
def add (P Q : G2Proj) : G2Proj :=
  let t0 := Fq2.mul P.x Q.x
  let t1 := Fq2.mul P.y Q.y
  let t2 := Fq2.mul P.z Q.z
  let t3 := Fq2.sub (Fq2.mul (Fq2.add P.x P.y) (Fq2.add Q.x Q.y)) (Fq2.add t0 t1)
  let t4 := Fq2.sub (Fq2.mul (Fq2.add P.y P.z) (Fq2.add Q.y Q.z)) (Fq2.add t1 t2)
  let y3 := Fq2.sub (Fq2.mul (Fq2.add P.x P.z) (Fq2.add Q.x Q.z)) (Fq2.add t0 t2)
  let t0 := Fq2.add (Fq2.add t0 t0) t0
  let t2 := Fq2.mul b12G2 t2
  let z3 := Fq2.add t1 t2
  let t1 := Fq2.sub t1 t2
  let y3 := Fq2.mul b12G2 y3
  let x3 := Fq2.sub (Fq2.mul t3 t1) (Fq2.mul t4 y3)
  let y3 := Fq2.add (Fq2.mul t1 z3) (Fq2.mul y3 t0)
  let z3 := Fq2.add (Fq2.mul z3 t4) (Fq2.mul t0 t3)
  ⟨x3, y3, z3⟩

/-- Renes-Costello-Batina (2015) Algorithm 9 complete doubling formula over `Fq2`
with `a = 0`, `b3' = 12(1 + u)`. -/
def double (P : G2Proj) : G2Proj :=
  let t0 := Fq2.sqr P.y
  let z3 := Fq2.add t0 t0
  let z3 := Fq2.add z3 z3
  let z3 := Fq2.add z3 z3
  let t1 := Fq2.mul P.y P.z
  let t2 := Fq2.mul b12G2 (Fq2.sqr P.z)
  let x3 := Fq2.mul t2 z3
  let y3 := Fq2.add t0 t2
  let z3 := Fq2.mul t1 z3
  let t2 := Fq2.add (Fq2.add t2 t2) t2
  let t0 := Fq2.sub t0 t2
  let y3 := Fq2.add x3 (Fq2.mul t0 y3)
  let t1 := Fq2.mul P.x P.y
  let x3 := Fq2.mul t0 t1
  let x3 := Fq2.add x3 x3
  ⟨x3, y3, z3⟩

/-- Executable projective equivalence check on `G2Proj` without field inversion. -/
def eq (P Q : G2Proj) : Bool :=
  if P.z == Fq2.zero then
    Q.z == Fq2.zero
  else if Q.z == Fq2.zero then
    false
  else
    Fq2.mul P.x Q.z == Fq2.mul Q.x P.z &&
    Fq2.mul P.y Q.z == Fq2.mul Q.y P.z

/-- Constant-time MSB-to-LSB double-and-add loop for `G2Proj.scalarMul`. -/
def scalarMulLoop (k : U256) (P acc : G2Proj) : Nat → G2Proj
  | 0 => acc
  | n + 1 =>
    let dbl := double acc
    let sum := add dbl P
    let mask := ctMask (u256Bit k n)
    scalarMulLoop k P (ctSelect mask sum dbl) n

/-- Branchless constant-time 256-bit scalar multiplication `[k] P` on `G2`. -/
def scalarMul (k : U256) (P : G2Proj) : G2Proj :=
  scalarMulLoop k P zero 256

end G2Proj

/-- Official IETF / Zcash BLS12-381 `G2` generator in Montgomery projective `Fq2` form. -/
def g2Generator : G2Proj :=
  let x0Std : U384 :=
    ⟨0xd48056c8c121bdb8, 0x0bac0326a805bbef, 0xb4510b647ae3d177,
     0xc6e47ad4fa403b02, 0x260805272dc51051, 0x024aa2b2f08f0a91⟩
  let x1Std : U384 :=
    ⟨0xe5ac7d055d042b7e, 0x334cf11213945d57, 0xb5da61bbdc7f5049,
     0x596bd0d09920b61a, 0x7dacd3a088274f65, 0x13e02b6052719f60⟩
  let y0Std : U384 :=
    ⟨0xe193548608b82801, 0x923ac9cc3baca289, 0x6d429a695160d12c,
     0xadfd9baa8cbdd3a7, 0x8cc9cdc6da2e351a, 0x0ce5d527727d6e11⟩
  let y1Std : U384 :=
    ⟨0xaaa9075ff05f79be, 0x3f370d275cec1da1, 0x267492ab572e99ab,
     0xcb3e287e85a763af, 0x32acd2b02bc28b99, 0x0606c4a02ea734cc⟩
  ⟨⟨Fq.toMont x0Std, Fq.toMont x1Std⟩, ⟨Fq.toMont y0Std, Fq.toMont y1Std⟩, Fq2.one⟩

end IxMP.Curve.Bls12381
