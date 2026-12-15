import IxMP.Curve.Secp256k1Proof

/-!
# Secp256k1 Curve Order & Official BIP-340 Schnorr Test Vectors (`IxCCTests.IxMP.Secp256k1Tests`)

Verifies secp256k1 base field `inv`/`sqrt`, complete curve arithmetic including the full 256-bit
group order `[n] G == O` and `[n - 1] G == -G`, official BIP-340 specification Vectors 0, 1, 2,
and 3 (bit-for-bit `bip340PublicKey`, 64-byte `bip340Sign`, and `bip340Verify`), negative
verification vectors (`r ≥ p`, `s ≥ n`, `pk ≥ p`, 1-bit tampering), and axiom fences.
-/

set_option autoImplicit false

namespace IxCCTests.IxMP.Secp256k1Tests

open IxMP.Fixed
open IxMP.Curve.Secp256k1

private def hexNibble (c : Char) : UInt8 :=
  if '0' ≤ c && c ≤ '9' then UInt8.ofNat (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then UInt8.ofNat (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then UInt8.ofNat (c.toNat - 'A'.toNat + 10)
  else 0

private def hexListToBytes : List Char → List UInt8
  | hi :: lo :: rest => ((hexNibble hi <<< 4) ||| hexNibble lo) :: hexListToBytes rest
  | _ => []

private def hexToBytes (s : String) : ByteArray :=
  ByteArray.mk (hexListToBytes s.toList).toArray

private def hexChar (n : Nat) : Char :=
  match n with
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3'
  | 4 => '4' | 5 => '5' | 6 => '6' | 7 => '7'
  | 8 => '8' | 9 => '9' | 10 => 'a' | 11 => 'b'
  | 12 => 'c' | 13 => 'd' | 14 => 'e' | _ => 'f'

private def bytesToHex (bs : ByteArray) : String :=
  String.ofList <| bs.data.toList.flatMap fun b =>
    [hexChar (b.toNat / 16), hexChar (b.toNat % 16)]

private def flipBit (bs : ByteArray) (idx : Nat) : ByteArray :=
  ByteArray.mk <| Array.ofFn (n := bs.size) fun i =>
    let b := bs.data[i.val]'i.isLt
    if i.val == idx then b ^^^ 0x01 else b

/-! ## Base Field `Fp` & Secp256k1 Curve Group Order KATs -/

#guard
  let a := secpGx
  let c := Fp.add (Fp.mul (Fp.sqr a) a) Fp.b7
  Fp.mul a (Fp.inv a) == Fp.one &&
  Fp.sqr (Fp.sqrt c) == c

#guard
  let G := SecpPoint.G
  let O := SecpPoint.O
  let g2 := SecpPoint.dbl G
  let g3 := SecpPoint.add g2 G
  let g5 := SecpPoint.add g2 g3
  SecpPoint.eqProj (SecpPoint.add O G) G &&
  SecpPoint.eqProj (SecpPoint.add G O) G &&
  SecpPoint.eqProj (SecpPoint.add G (SecpPoint.neg G)) O &&
  SecpPoint.eqProj (SecpPoint.add G G) g2 &&
  SecpPoint.eqProj (SecpPoint.scalarMul (U256.ofNat 5) G) g5 &&
  SecpPoint.eqProj (SecpPoint.scalarMul secpN G) O &&
  SecpPoint.eqProj (SecpPoint.scalarMul (U256.ofNat (secpNNat - 1)) G) (SecpPoint.neg G)

/-! ## Official BIP-340 Specification Test Vectors (Vectors 0, 1, 2, 3) -/

private def checkBip340Vector (skHex pkHex auxHex msgHex sigHex : String) : Bool :=
  let sk := hexToBytes skHex
  let aux := hexToBytes auxHex
  let msg := hexToBytes msgHex
  let pkExpected := hexToBytes pkHex
  let pkOk :=
    match bip340PublicKey sk with
    | some pk => bytesToHex pk == bytesToHex pkExpected
    | none => false
  let sig := bip340Sign sk msg aux
  let sigExpected := hexToBytes sigHex
  pkOk && bytesToHex sig == bytesToHex sigExpected && bip340Verify pkExpected msg sig

-- BIP-340 Vector 0
#guard checkBip340Vector
  "0000000000000000000000000000000000000000000000000000000000000003"
  "F9308A019258C31049344F85F89D5229B531C845836F99B08601F113BCE036F9"
  "0000000000000000000000000000000000000000000000000000000000000000"
  "0000000000000000000000000000000000000000000000000000000000000000"
  ("E907831F80848D1069A5371B402410364BDF1C5F8307B0084C55F1CE2DCA8215" ++
   "25F66A4A85EA8B71E482A74F382D2CE5EBEEE8FDB2172F477DF4900D310536C0")

-- BIP-340 Vector 1
#guard checkBip340Vector
  "B7E151628AED2A6ABF7158809CF4F3C762E7160F38B4DA56A784D9045190CFEF"
  "DFF1D77F2A671C5F36183726DB2341BE58FEAE1DA2DECED843240F7B502BA659"
  "0000000000000000000000000000000000000000000000000000000000000001"
  "243F6A8885A308D313198A2E03707344A4093822299F31D0082EFA98EC4E6C89"
  ("6896BD60EEAE296DB48A229FF71DFE071BDE413E6D43F917DC8DCF8C78DE3341" ++
   "8906D11AC976ABCCB20B091292BFF4EA897EFCB639EA871CFA95F6DE339E4B0A")

-- BIP-340 Vector 2 (exercises odd-y secret key negation `d = n - d'`)
#guard checkBip340Vector
  "C90FDAA22168C234C4C6628B80DC1CD129024E088A67CC74020BBEA63B14E5C9"
  "DD308AFEC5777E13121FA72B9CC1B7CC0139715309B086C960E18FD969774EB8"
  "C87AA53824B4D7AE2EB035A2B5BBBCCC080E76CDC6D1692C4B0B62D798E6D906"
  "7E2D58D8B3BCDF1ABADEC7829054F90DDA9805AAB56C77333024B9D0A508B75C"
  ("5831AAEED7B44BB74E5EAB94BA9D4294C49BCF2A60728D8B4C200F50DD313C1B" ++
   "AB745879A5AD954A72C45A91C3A51D3C7ADEA98D82F8481E0E1E03674A6F3FB7")

-- BIP-340 Vector 3 (exercises odd-y nonce negation `k = n - k'` and all-0xFF aux/msg)
#guard checkBip340Vector
  "0B432B2677937381AEF05BB02A66ECD012773062CF3FA2549E44F58ED2401710"
  "25D1DFF95105F5253C4022F628A996AD3A0D95FBF21D468A1B33F8C160D8F517"
  "FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF"
  "FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF"
  ("7EB0509757E246F19449885651611CB965ECC1A187DD51B64FDA1EDC9637D5EC" ++
   "97582B9CB13DB3933705B32BA982AF5AF25FD78881EBB32771FC5922EFC66EA3")

/-! ## Negative BIP-340 Verification & Tampering Tests -/

#guard
  let pk0 := hexToBytes "F9308A019258C31049344F85F89D5229B531C845836F99B08601F113BCE036F9"
  let msg0 := hexToBytes "0000000000000000000000000000000000000000000000000000000000000000"
  let sig0 := hexToBytes
    ("E907831F80848D1069A5371B402410364BDF1C5F8307B0084C55F1CE2DCA8215" ++
     "25F66A4A85EA8B71E482A74F382D2CE5EBEEE8FDB2172F477DF4900D310536C0")
  let pBytes := natToBytes32BE secpPNat
  let nBytes := natToBytes32BE secpNNat
  let sigRgeP := pBytes ++ sig0.extract 32 64
  let sigSgeN := sig0.extract 0 32 ++ nBytes
  let pkNotOnCurve :=
    hexToBytes "EEFDEA4CDB677750A420FEE807EACF21EB9898AE79B9768766E4FAA04A2D4A34"
  !bip340Verify pk0 (flipBit msg0 0) sig0 &&
  !bip340Verify pk0 msg0 (flipBit sig0 0) &&
  !bip340Verify pk0 msg0 (flipBit sig0 32) &&
  !bip340Verify (flipBit pk0 0) msg0 sig0 &&
  !bip340Verify pk0 msg0 sigRgeP &&
  !bip340Verify pk0 msg0 sigSgeN &&
  !bip340Verify pBytes msg0 sig0 &&
  !bip340Verify pkNotOnCurve msg0 sig0 &&
  !bip340Verify (pk0.extract 0 31) msg0 sig0 &&
  !bip340Verify pk0 msg0 (sig0.extract 0 63)

/-! ## Axiom Fences -/

/--
info: 'IxMP.Curve.Secp256k1.Fp.toNat_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms IxMP.Curve.Secp256k1.Fp.toNat_mul

/--
info: 'IxMP.Curve.Secp256k1.liftX_even_and_on_curve' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms IxMP.Curve.Secp256k1.liftX_even_and_on_curve

/--
info: 'IxMP.Curve.Secp256k1.bip340Verify_rejects_r_ge_p' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms IxMP.Curve.Secp256k1.bip340Verify_rejects_r_ge_p

/--
info: 'IxMP.Curve.Secp256k1.bip340Verify_rejects_s_ge_n' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms IxMP.Curve.Secp256k1.bip340Verify_rejects_s_ge_n

end IxCCTests.IxMP.Secp256k1Tests
