import IxMP.Field.Curve25519
import IxMP.Sig.Bls12381Sig
import IxMP.Cipher.ChaCha20Poly1305

/-!
# Certified RFC 9180 HPKE (`IxMP.Protocol.Hpke`)

Pure-Lean specification-exact implementation of RFC 9180 Hybrid Public Key Encryption for the
ciphersuite `DHKEM(X25519, HKDF-SHA256)` (`0x0020`) + `HKDF-SHA256` (`0x0001`) +
`ChaCha20Poly1305` (`0x0003`):

- **RFC 9180 §4 & §7.1 DHKEM(X25519, HKDF-SHA256)**: `labeledExtract`, `labeledExpand`,
  `deriveKeyPair`, `extractAndExpand`, `encap`, `decap`, `authEncap`, `authDecap` (with
  all-zero DH output rejection per RFC 9180 §7.1.4).
- **RFC 9180 §5.1–5.3 KeySchedule, Context & Nonce Schedule**: `HpkeContext`, `keySchedule`,
  `computeNonce`, `ctxSeal`, `ctxOpen` (with sequence-number overflow guard `seq ≥ 2^96 - 1`
  and constant-time AEAD tag verification), and `ctxExport`.
- **Single-shot Base / PSK / Auth APIs**: `hpkeSealBase`, `hpkeOpenBase`, `hpkeSealPsk`,
  `hpkeOpenPsk`, `hpkeSealAuth`, `hpkeOpenAuth`.
-/

set_option autoImplicit false

namespace IxMP.Protocol.Hpke

open IxMP.Field.Curve25519
open IxMP.Sig.Bls12381Sig
open IxMP.Cipher.ChaCha20Poly1305

/-! ## RFC 9180 Ciphersuite Identifiers & Byte Helpers -/

/-- DHKEM(X25519, HKDF-SHA256) KEM identifier (`0x0020`). -/
def kemIdX25519 : Nat := 0x0020

/-- HKDF-SHA256 KDF identifier (`0x0001`). -/
def kdfIdSha256 : Nat := 0x0001

/-- ChaCha20Poly1305 AEAD identifier (`0x0003`). -/
def aeadIdChaCha20 : Nat := 0x0003

/-- HPKE Base mode identifier (`0x00`). -/
def modeBase : UInt8 := 0x00

/-- HPKE PSK mode identifier (`0x01`). -/
def modePsk : UInt8 := 0x01

/-- HPKE Auth mode identifier (`0x02`). -/
def modeAuth : UInt8 := 0x02

/-- HPKE AuthPSK mode identifier (`0x03`). -/
def modeAuthPsk : UInt8 := 0x03

/-- RFC 9180 §5.2 maximum message sequence number (`2^96 - 1` for `N_n = 12`). -/
def maxSeq : Nat := 2 ^ 96 - 1

/-- RFC 9180 §4.1 KEM suite ID: `"KEM" || I2OSP(0x0020, 2)`. -/
def kemSuiteId : ByteArray :=
  pushBE16 "KEM".toUTF8 kemIdX25519

/-- RFC 9180 §5.1 HPKE suite ID:
`"HPKE" || I2OSP(0x0020, 2) || I2OSP(0x0001, 2) || I2OSP(0x0003, 2)`. -/
def hpkeSuiteId : ByteArray :=
  pushBE16 (pushBE16 (pushBE16 "HPKE".toUTF8 kemIdX25519) kdfIdSha256) aeadIdChaCha20

/-- RFC 7748 Curve25519 base point `u = 9` (32 little-endian bytes). -/
def x25519BasePoint : ByteArray :=
  IxMP.Sig.Bls12381Sig.pushZeros 31 ((ByteArray.emptyWithCapacity 32).push 9)

/-- Compute the X25519 public key `X25519(sk, 9)`. -/
def x25519Base (sk : ByteArray) : ByteArray :=
  x25519 sk x25519BasePoint

/-- Transparent concatenation `a || b` built via `pushBytesChunk`. -/
def appendBytes (a b : ByteArray) : ByteArray :=
  pushBytesChunk b b.size 0 a

/-- Transparent `len`-byte slice of `bs` starting at offset `off`. -/
def sliceBytes (bs : ByteArray) (off len : Nat) : ByteArray :=
  pushBytesChunk bs len off (ByteArray.emptyWithCapacity len)

/-- Check whether every byte in `bs` is `0` (branchless OR accumulation). -/
def orAllBytesLoop (bs : ByteArray) : Nat → Nat → UInt8 → UInt8
  | 0, _, acc => acc
  | rem + 1, i, acc => orAllBytesLoop bs rem (i + 1) (acc ||| IxMP.Sig.Bls12381Sig.getByteD bs i)

/-- Return `true` iff `bs` is all zeros (for RFC 9180 §7.1.4 low-order DH point rejection). -/
def isAllZero (bs : ByteArray) : Bool :=
  orAllBytesLoop bs bs.size 0 0 == 0

/-! ## RFC 9180 §4 Labeled HKDF & §7.1 DHKEM(X25519, HKDF-SHA256) -/

/-- RFC 9180 §4 `LabeledExtract(salt, label, ikm)` under `suiteId`. -/
def labeledExtract (suiteId salt : ByteArray) (label : String) (ikm : ByteArray) : ByteArray :=
  let labeledIkm := "HPKE-v1".toUTF8 ++ suiteId ++ label.toUTF8 ++ ikm
  hkdfExtract salt labeledIkm

/-- RFC 9180 §4 `LabeledExpand(prk, label, info, L)` under `suiteId`. -/
def labeledExpand (suiteId prk : ByteArray) (label : String) (info : ByteArray)
    (len : Nat) : ByteArray :=
  let labeledInfo := pushBE16 ByteArray.empty len ++ "HPKE-v1".toUTF8 ++ suiteId ++
    label.toUTF8 ++ info
  hkdfExpand prk labeledInfo len

/-- RFC 9180 §7.1.3 `DeriveKeyPair(ikm)` for DHKEM(X25519, HKDF-SHA256), returning `(sk, pk)`. -/
def deriveKeyPair (ikm : ByteArray) : ByteArray × ByteArray :=
  let dkpPrk := labeledExtract kemSuiteId ByteArray.empty "dkp_prk" ikm
  let sk := labeledExpand kemSuiteId dkpPrk "sk" ByteArray.empty 32
  (sk, x25519Base sk)

/-- RFC 9180 §4.1 `ExtractAndExpand(dh, kem_context)` returning a 32-byte shared secret. -/
def extractAndExpand (dh kemContext : ByteArray) : ByteArray :=
  let eaePrk := labeledExtract kemSuiteId ByteArray.empty "eae_prk" dh
  labeledExpand kemSuiteId eaePrk "shared_secret" kemContext 32

/-- RFC 9180 §4.1 `Encap(pkR)` with explicit ephemeral secret `skE`, returning
`some (shared_secret, enc)` or `none` if the X25519 DH output is all zeros. -/
def encap (pkR skE : ByteArray) : Option (ByteArray × ByteArray) :=
  let dh := x25519 skE pkR
  if isAllZero dh then none
  else
    let enc := x25519Base skE
    let kemContext := enc ++ pkR
    some (extractAndExpand dh kemContext, enc)

/-- RFC 9180 §4.1 `Decap(enc, skR)`, returning `some shared_secret` or `none` if the X25519 DH
output is all zeros. -/
def decap (enc skR : ByteArray) : Option ByteArray :=
  let dh := x25519 skR enc
  if isAllZero dh then none
  else
    let pkR := x25519Base skR
    let kemContext := enc ++ pkR
    some (extractAndExpand dh kemContext)

/-- RFC 9180 §4.1 `AuthEncap(pkR, skS)` with explicit ephemeral secret `skE`, returning
`some (shared_secret, enc)` or `none` if either X25519 DH output is all zeros. -/
def authEncap (pkR skE skS : ByteArray) : Option (ByteArray × ByteArray) :=
  let dh1 := x25519 skE pkR
  let dh2 := x25519 skS pkR
  if isAllZero dh1 || isAllZero dh2 then none
  else
    let enc := x25519Base skE
    let pkS := x25519Base skS
    let kemContext := enc ++ pkR ++ pkS
    some (extractAndExpand (dh1 ++ dh2) kemContext, enc)

/-- RFC 9180 §4.1 `AuthDecap(enc, skR, pkS)`, returning `some shared_secret` or `none` if either
X25519 DH output is all zeros. -/
def authDecap (enc skR pkS : ByteArray) : Option ByteArray :=
  let dh1 := x25519 skR enc
  let dh2 := x25519 skR pkS
  if isAllZero dh1 || isAllZero dh2 then none
  else
    let pkR := x25519Base skR
    let kemContext := enc ++ pkR ++ pkS
    some (extractAndExpand (dh1 ++ dh2) kemContext)

/-! ## RFC 9180 §5.1–5.3 KeySchedule, Context & Single-Shot Encryption -/

/-- RFC 9180 §5.1 HPKE encryption/decryption context state. -/
structure HpkeContext where
  key : ByteArray
  baseNonce : ByteArray
  exporterSecret : ByteArray
  seq : Nat
  deriving DecidableEq, Inhabited

/-- RFC 9180 §5.1 `KeySchedule(mode, shared_secret, info, psk, psk_id)`. -/
def keySchedule (mode : UInt8) (sharedSecret info psk pskId : ByteArray) : HpkeContext :=
  let pskIdHash := labeledExtract hpkeSuiteId ByteArray.empty "psk_id_hash" pskId
  let infoHash := labeledExtract hpkeSuiteId ByteArray.empty "info_hash" info
  let ksContext := (ByteArray.empty.push mode) ++ pskIdHash ++ infoHash
  let secret := labeledExtract hpkeSuiteId sharedSecret "secret" psk
  let key := labeledExpand hpkeSuiteId secret "key" ksContext 32
  let baseNonce := labeledExpand hpkeSuiteId secret "base_nonce" ksContext 12
  let exporterSecret := labeledExpand hpkeSuiteId secret "exp" ksContext 32
  { key := key
    baseNonce := baseNonce
    exporterSecret := exporterSecret
    seq := 0 }

/-- Byte `i` (`0 ≤ i < 12`) of big-endian `I2OSP(seq, 12)`. -/
@[inline] def seqByteBE12 (seq i : Nat) : UInt8 :=
  UInt8.ofNat ((seq / 256 ^ (11 - i)) % 256)

/-- Compute `rem` bytes of `baseNonce XOR I2OSP(seq, 12)` starting at byte index `i`. -/
def computeNonceLoop (baseNonce : ByteArray) (seq : Nat) : Nat → Nat → ByteArray → ByteArray
  | 0, _, out => out
  | rem + 1, i, out =>
    let b := IxMP.Sig.Bls12381Sig.getByteD baseNonce i ^^^ seqByteBE12 seq i
    computeNonceLoop baseNonce seq rem (i + 1) (out.push b)

/-- RFC 9180 §5.2 `ComputeNonce(seq) = base_nonce XOR I2OSP(seq, 12)`. -/
def computeNonce (baseNonce : ByteArray) (seq : Nat) : ByteArray :=
  computeNonceLoop baseNonce seq 12 0 (ByteArray.emptyWithCapacity 12)

/-- RFC 9180 §5.2 `ContextS.Seal(aad, pt)`: encrypts `pt` under `ComputeNonce(ctx.seq)`,
returns `some (ct || tag16, { ctx with seq := ctx.seq + 1 })`, or `none` on sequence overflow. -/
def ctxSeal (ctx : HpkeContext) (aad pt : ByteArray) : Option (ByteArray × HpkeContext) :=
  if ctx.seq ≥ maxSeq then none
  else
    let nonce := computeNonce ctx.baseNonce ctx.seq
    let (ct, tag) := aeadEncrypt ctx.key nonce aad pt
    some (appendBytes ct tag, { ctx with seq := ctx.seq + 1 })

/-- RFC 9180 §5.2 `ContextR.Open(aad, ctWithTag)`: verifies the trailing 16-byte tag in constant
time and decrypts `ct`, returning `some (pt, { ctx with seq := ctx.seq + 1 })` or `none`. -/
def ctxOpen (ctx : HpkeContext) (aad ctWithTag : ByteArray) : Option (ByteArray × HpkeContext) :=
  if ctx.seq ≥ maxSeq then none
  else if ctWithTag.size < 16 then none
  else
    let ctLen := ctWithTag.size - 16
    let ct := sliceBytes ctWithTag 0 ctLen
    let tag := sliceBytes ctWithTag ctLen 16
    let nonce := computeNonce ctx.baseNonce ctx.seq
    match aeadDecrypt ctx.key nonce aad ct tag with
    | some pt => some (pt, { ctx with seq := ctx.seq + 1 })
    | none => none

/-- RFC 9180 §5.3 `Context.Export(exporter_context, L)` returning `L` exported secret bytes. -/
def ctxExport (ctx : HpkeContext) (exporterContext : ByteArray) (len : Nat) : ByteArray :=
  labeledExpand hpkeSuiteId ctx.exporterSecret "sec" exporterContext len

/-- RFC 9180 §6.1 Single-shot Base-mode encryption (`SealBase`). -/
def hpkeSealBase (pkR skE info aad pt : ByteArray) : Option (ByteArray × ByteArray) :=
  (encap pkR skE).bind fun p =>
    (ctxSeal (keySchedule modeBase p.1 info ByteArray.empty ByteArray.empty) aad pt).map
      fun q => (p.2, q.1)

/-- RFC 9180 §6.1 Single-shot Base-mode decryption (`OpenBase`). -/
def hpkeOpenBase (enc skR info aad ctTag : ByteArray) : Option ByteArray :=
  (decap enc skR).bind fun sharedSecret =>
    (ctxOpen (keySchedule modeBase sharedSecret info ByteArray.empty ByteArray.empty) aad ctTag).map
      Prod.fst

/-- RFC 9180 §6.2 Single-shot PSK-mode encryption (`SealPSK`). -/
def hpkeSealPsk (pkR skE info psk pskId aad pt : ByteArray) : Option (ByteArray × ByteArray) :=
  (encap pkR skE).bind fun p =>
    (ctxSeal (keySchedule modePsk p.1 info psk pskId) aad pt).map fun q => (p.2, q.1)

/-- RFC 9180 §6.2 Single-shot PSK-mode decryption (`OpenPSK`). -/
def hpkeOpenPsk (enc skR info psk pskId aad ctTag : ByteArray) : Option ByteArray :=
  (decap enc skR).bind fun sharedSecret =>
    (ctxOpen (keySchedule modePsk sharedSecret info psk pskId) aad ctTag).map Prod.fst

/-- RFC 9180 §6.3 Single-shot Auth-mode encryption (`SealAuth`). -/
def hpkeSealAuth (pkR skE skS info aad pt : ByteArray) : Option (ByteArray × ByteArray) :=
  (authEncap pkR skE skS).bind fun p =>
    (ctxSeal (keySchedule modeAuth p.1 info ByteArray.empty ByteArray.empty) aad pt).map
      fun q => (p.2, q.1)

/-- RFC 9180 §6.3 Single-shot Auth-mode decryption (`OpenAuth`). -/
def hpkeOpenAuth (enc skR pkS info aad ctTag : ByteArray) : Option ByteArray :=
  (authDecap enc skR pkS).bind fun sharedSecret =>
    (ctxOpen (keySchedule modeAuth sharedSecret info ByteArray.empty ByteArray.empty) aad ctTag).map
      Prod.fst

end IxMP.Protocol.Hpke
