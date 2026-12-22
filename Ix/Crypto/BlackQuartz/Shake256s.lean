/-
  FIPS 205 `SLH-DSA-SHAKE-256s` (`F9 21`) over pure `Keccak-f[1600]` / `SHAKE256`.

  Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `partial`.
-/

module

public import Ix.Crypto.BlackQuartz.Params
public import Ix.Crypto.BlackQuartz.Shake256

set_option autoImplicit false

@[expose] public section

namespace Ix.Crypto.BlackQuartz.Shake256s

open Ix.Crypto.BlackQuartz.Shake256

/-- FIPS 205 §11.1 `SHAKE256` tweakable hash suite. -/
def hashSuite : SlhHash :=
  { f := fun pkSeed adrs m1 =>
      shake256 (pkSeed ++ adrs ++ m1) nBytes
    h := fun pkSeed adrs left right =>
      shake256 (pkSeed ++ adrs ++ left ++ right) nBytes
    tl := fun pkSeed adrs ml =>
      shake256 (pkSeed ++ adrs ++ ml) nBytes
    prf := fun pkSeed skSeed adrs =>
      shake256 (pkSeed ++ adrs ++ skSeed) nBytes
    prfMsg := fun skPrf optRand msg =>
      shake256 (skPrf ++ optRand ++ msg) nBytes
    hMsg := fun r pkSeed pkRoot msg =>
      shake256 (r ++ pkSeed ++ pkRoot ++ msg) mBytes }

/-- FIPS 205 Algorithm 18: deterministic key generation from `(SK.seed, SK.prf, PK.seed)`. -/
def keygenFromSeeds (skSeed skPrf pkSeed : ByteArray) : KeyPair :=
  keygenInternal hashSuite skSeed skPrf pkSeed

/-- Pure-mode signing with explicit `optRand` (FIPS 205 Algorithm 22)
and mandatory verify-after-sign abort. -/
def signWithOptRand (sk ctx msg optRand : ByteArray)
    (faultFlipByte? : Option Nat := none) : Except SignError ByteArray :=
  signPureWithOptRand hashSuite sk ctx msg optRand faultFlipByte?

/-- Pure-mode deterministic signing (`optRand = PK.seed`, FIPS 205 Algorithm 22)
with verify-after-sign abort. -/
def signDeterministic (sk ctx msg : ByteArray) : Except SignError ByteArray :=
  signPureDeterministic hashSuite sk ctx msg

/-- Fault-injection helper flipping one bit before mandatory verify-after-sign. -/
def signWithFault (sk ctx msg optRand : ByteArray) (flipByteIdx : Nat) :
    Except SignError ByteArray :=
  signPureWithOptRand hashSuite sk ctx msg optRand (some flipByteIdx)

/-- Pure-mode verification (FIPS 205 Algorithm 24, `ctx.size ≤ 255`). -/
def verify (pk ctx msg sig : ByteArray) : Bool :=
  verifyPure hashSuite pk ctx msg sig

/-- Internal-interface signing (FIPS 205 Algorithm 19). -/
def signInternal' (msg sk optRand : ByteArray) : ByteArray :=
  signInternal hashSuite msg sk optRand

/-- Internal-interface verification (FIPS 205 Algorithm 20). -/
def verifyInternal' (msg sig pk : ByteArray) : Bool :=
  verifyInternal hashSuite msg sig pk

end Ix.Crypto.BlackQuartz.Shake256s
