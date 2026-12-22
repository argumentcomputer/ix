/-
  `SLH-DSA-BLAKE2b-256s` (`F9 20`) instantiated with `Ix.Crypto.Blake2b512`
  and the frozen 16-byte `DomainTag.slhDsa{F,H,Tl,Hmsg,Prf,PrfMsg}` tags.

  Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `partial`.
-/

module

public import Ix.Crypto.Blake2b512
public import Ix.Crypto.BlackQuartz.Params

set_option autoImplicit false

@[expose] public section

namespace Ix.Crypto.BlackQuartz.Blake2b256s

open Ix.Crypto.Blake2b512

def initF      : Digest64 := DomainTag.initState .slhDsaF
def initH      : Digest64 := DomainTag.initState .slhDsaH
def initTl     : Digest64 := DomainTag.initState .slhDsaTl
def initHmsg   : Digest64 := DomainTag.initState .slhDsaHmsg
def persPrf    : ByteArray := DomainTag.personal .slhDsaPrf
def persPrfMsg : ByteArray := DomainTag.personal .slhDsaPrfMsg

@[inline] def truncN (d : Digest64) : ByteArray :=
  d.toBytes.extract 0 nBytes

@[inline] def truncM (d : Digest64) : ByteArray :=
  d.toBytes.extract 0 mBytes

/-- `BLAKE2b-512` tweakable hash suite matching `crates/blackquartz/src/blake2b_256s.rs` bit-for-bit. -/
def hashSuite : SlhHash :=
  { f := fun pkSeed adrs m1 =>
      truncN (hashWithInit initF (pkSeed ++ adrs ++ m1))
    h := fun pkSeed adrs left right =>
      truncN (hashWithInit initH (pkSeed ++ adrs ++ left ++ right))
    tl := fun pkSeed adrs ml =>
      truncN (hashWithInit initTl (pkSeed ++ adrs ++ ml))
    prf := fun pkSeed skSeed adrs =>
      truncN (hashKeyed skSeed persPrf (pkSeed ++ adrs))
    prfMsg := fun skPrf optRand msg =>
      truncN (hashKeyed skPrf persPrfMsg (optRand ++ msg))
    hMsg := fun r pkSeed pkRoot msg =>
      truncM (hashWithInit initHmsg (r ++ pkSeed ++ pkRoot ++ msg)) }

/-- Exposed `H_msg` for Lean↔Rust parity testing. -/
def hMsg (r pkSeed pkRoot msg : ByteArray) : ByteArray :=
  hashSuite.hMsg r pkSeed pkRoot msg

/-- Exposed `PRF_msg` for Lean↔Rust parity testing. -/
def prfMsg (skPrf optRand msg : ByteArray) : ByteArray :=
  hashSuite.prfMsg skPrf optRand msg

/-- Deterministic key generation from `(SK.seed, SK.prf, PK.seed)`. -/
def keygenFromSeeds (skSeed skPrf pkSeed : ByteArray) : KeyPair :=
  keygenInternal hashSuite skSeed skPrf pkSeed

/-- Pure-mode signing with explicit `optRand` (hedged caller passes OS CSPRNG bytes)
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

/-- Pure-mode verification (`ctx.size ≤ 255`). -/
def verify (pk ctx msg sig : ByteArray) : Bool :=
  verifyPure hashSuite pk ctx msg sig

/-- Internal-interface signing (FIPS 205 Algorithm 19). -/
def signInternal' (msg sk optRand : ByteArray) : ByteArray :=
  signInternal hashSuite msg sk optRand

/-- Internal-interface verification (FIPS 205 Algorithm 20). -/
def verifyInternal' (msg sig pk : ByteArray) : Bool :=
  verifyInternal hashSuite msg sig pk

end Ix.Crypto.BlackQuartz.Blake2b256s
