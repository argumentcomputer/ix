/-
  BlackQuartz shared FIPS 205 `256s` parameters, 32-byte big-endian `ADRS`,
  generic Algorithms 1–24 (`wots`, `xmss`, `ht`, `fors`, `keygen`, `sign`,
  `verify` with mandatory verify-after-sign fault-injection abort).

  Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `partial`.
-/

module

set_option autoImplicit false

@[expose] public section

namespace Ix.Crypto.BlackQuartz

/-! ## FIPS 205 `256s` Parameter Constants -/

/-- Hash output / security parameter length `n` in bytes. -/
def nBytes : Nat := 32
/-- Total hypertree height `h`. -/
def treeH : Nat := 64
/-- Number of hypertree layers `d`. -/
def treeD : Nat := 8
/-- Height of each XMSS subtree `h' = h / d`. -/
def treeHp : Nat := 8
/-- Height of each FORS tree `a`. -/
def forsA : Nat := 14
/-- Number of FORS trees `k`. -/
def forsK : Nat := 22
/-- Winternitz bit-width `lg_w`. -/
def lgW : Nat := 4
/-- Winternitz parameter `w = 2^lg_w`. -/
def wParam : Nat := 16
/-- WOTS+ message chain count `len_1 = 2 * n`. -/
def wotsLen1 : Nat := 64
/-- WOTS+ checksum chain count `len_2`. -/
def wotsLen2 : Nat := 3
/-- Total WOTS+ chain count `len = len_1 + len_2`. -/
def wotsLen : Nat := 67

/-- FORS message digest bytes `ceil(k * a / 8)`. -/
def mdLen : Nat := (forsK * forsA + 7) / 8
/-- Hypertree index bytes `ceil((h - h/d) / 8)`. -/
def idxTreeLen : Nat := (treeH - treeHp + 7) / 8
/-- Leaf index bytes `ceil((h/d) / 8)`. -/
def idxLeafLen : Nat := (treeHp + 7) / 8
/-- Output length `m` of `H_msg` in bytes. -/
def mBytes : Nat := mdLen + idxTreeLen + idxLeafLen

/-- Public key byte length (`PK.seed || PK.root`). -/
def pkBytes : Nat := 2 * nBytes
/-- Secret key byte length (`SK.seed || SK.prf || PK.seed || PK.root`). -/
def skBytes : Nat := 4 * nBytes
/-- Single WOTS+ signature byte length `len * n`. -/
def sigWotsBytes : Nat := wotsLen * nBytes
/-- FORS signature byte length `k * (1 + a) * n`. -/
def sigForsBytes : Nat := forsK * (1 + forsA) * nBytes
/-- Single XMSS signature byte length `(len + h') * n`. -/
def sigXmssBytes : Nat := (wotsLen + treeHp) * nBytes
/-- Hypertree signature byte length `d * (len + h') * n`. -/
def sigHtBytes : Nat := treeD * sigXmssBytes
/-- Total SLH-DSA-256s signature byte length (`R || SIG_FORS || SIG_HT`). -/
def sigBytes : Nat := nBytes + sigForsBytes + sigHtBytes
/-- Maximum pure-mode context length per FIPS 205 Algorithms 22 & 24. -/
def maxContextBytes : Nat := 255

theorem params_consistent :
    treeHp = treeH / treeD ∧
    wParam = 2 ^ lgW ∧
    wotsLen1 = 2 * nBytes ∧
    wotsLen = wotsLen1 + wotsLen2 ∧
    mdLen = 39 ∧
    idxTreeLen = 7 ∧
    idxLeafLen = 1 ∧
    mBytes = 47 ∧
    pkBytes = 64 ∧
    skBytes = 128 ∧
    sigForsBytes = 10560 ∧
    sigXmssBytes = 2400 ∧
    sigHtBytes = 19200 ∧
    sigBytes = 29792 := by
  decide

/-! ## Algorithm & Error Types -/

/-- `BlackQuartz` Cat-5 signature algorithm identifier. -/
inductive Algorithm where
  | blake2b256s
  | shake256s
  deriving BEq, DecidableEq, Repr, Inhabited, Hashable

/-- Errors returned by pure-mode signing operations. -/
inductive SignError where
  | contextTooLong (len : Nat)
  | invalidKeyLength (len : Nat)
  | invalidOptRandLength (len : Nat)
  | faultDetected
  deriving BEq, DecidableEq, Repr

/-- Keypair returned by `keygenFromSeeds`. -/
structure KeyPair where
  sk : ByteArray
  pk : ByteArray
  deriving BEq, Inhabited

/-! ## Byte & FIPS 205 Utility Helpers -/

@[inline] def byteAt (b : ByteArray) (i : Nat) : UInt8 :=
  if h : i < b.size then b[i]'h else 0

/-- Append a 32-bit unsigned integer in big-endian byte order. -/
@[inline] def pushU32BE (out : ByteArray) (x : UInt32) : ByteArray :=
  (((out.push (x >>> 24).toUInt8).push (x >>> 16).toUInt8).push
    (x >>> 8).toUInt8).push x.toUInt8

/-- Append a 64-bit unsigned integer in big-endian byte order. -/
@[inline] def pushU64BE (out : ByteArray) (x : UInt64) : ByteArray :=
  (((((((out.push (x >>> 56).toUInt8).push (x >>> 48).toUInt8).push
    (x >>> 40).toUInt8).push (x >>> 32).toUInt8).push
    (x >>> 24).toUInt8).push (x >>> 16).toUInt8).push
    (x >>> 8).toUInt8).push x.toUInt8

/-- Read a 32-bit big-endian integer from `b` at byte offset `off`. -/
@[inline] def readU32BE (b : ByteArray) (off : Nat) : UInt32 :=
  ((byteAt b off).toUInt32 <<< 24)
    ||| ((byteAt b (off + 1)).toUInt32 <<< 16)
    ||| ((byteAt b (off + 2)).toUInt32 <<< 8)
    ||| (byteAt b (off + 3)).toUInt32

/-- FIPS 205 Algorithm 2: big-endian byte slice `b[off..off+len]` to `UInt64` (`len ≤ 8`). -/
def toIntBE (b : ByteArray) (off len : Nat) : UInt64 :=
  Id.run do
    let mut total : UInt64 := 0
    for i in [0:len] do
      total := (total <<< 8) ||| (byteAt b (off + i)).toUInt64
    return total

/-- Write a 32-bit big-endian integer into `b` at `off` (requires `off + 4 ≤ b.size`). -/
@[inline] def setU32BE (b : ByteArray) (off : Nat) (x : UInt32) : ByteArray :=
  let b := b.set! off (x >>> 24).toUInt8
  let b := b.set! (off + 1) (x >>> 16).toUInt8
  let b := b.set! (off + 2) (x >>> 8).toUInt8
  b.set! (off + 3) x.toUInt8

/-- Write a 64-bit big-endian integer into `b` at `off` (requires `off + 8 ≤ b.size`). -/
@[inline] def setU64BE (b : ByteArray) (off : Nat) (x : UInt64) : ByteArray :=
  let b := b.set! off (x >>> 56).toUInt8
  let b := b.set! (off + 1) (x >>> 48).toUInt8
  let b := b.set! (off + 2) (x >>> 40).toUInt8
  let b := b.set! (off + 3) (x >>> 32).toUInt8
  let b := b.set! (off + 4) (x >>> 24).toUInt8
  let b := b.set! (off + 5) (x >>> 16).toUInt8
  let b := b.set! (off + 6) (x >>> 8).toUInt8
  b.set! (off + 7) x.toUInt8

/-- FIPS 205 Algorithm 4: `base_2^b(x, b, outLen)` MSB-first for `b ∈ {4, 14}`. -/
def base2b (x : ByteArray) (b outLen : Nat) : Array UInt32 :=
  Id.run do
    let b64 : UInt64 := b.toUInt64
    let mask : UInt64 := ((1 : UInt64) <<< b64) - 1
    let mut inIdx : Nat := 0
    let mut bits : Nat := 0
    let mut total : UInt64 := 0
    let mut out : Array UInt32 := Array.emptyWithCapacity outLen
    for _ in [0:outLen] do
      let need := if bits < b then (b - bits + 7) / 8 else 0
      for _ in [0:need] do
        total := (total <<< 8) ||| (byteAt x inIdx).toUInt64
        inIdx := inIdx + 1
        bits := bits + 8
      bits := bits - b
      let digit : UInt32 := ((total >>> bits.toUInt64) &&& mask).toUInt32
      out := out.push digit
      let keepMask : UInt64 := if bits == 0 then 0 else ((1 : UInt64) <<< bits.toUInt64) - 1
      total := total &&& keepMask
    return out

/-- Pure-mode message representative `0x00 || len(ctx) || ctx || msg` (FIPS 205 Algs 22 & 24). -/
def encodePureMessage (ctx msg : ByteArray) : Except SignError ByteArray :=
  if ctx.size > maxContextBytes then
    .error (.contextTooLong ctx.size)
  else
    let hdr := (ByteArray.emptyWithCapacity (2 + ctx.size + msg.size)).push 0x00 |>.push ctx.size.toUInt8
    .ok (hdr ++ ctx ++ msg)

/-- Hex decoding helper for KAT fixtures (pure total, zero `@[extern]`). -/
def hexVal? (c : Char) : Option UInt8 :=
  let v := c.toNat
  if 48 ≤ v ∧ v ≤ 57 then some (v - 48).toUInt8
  else if 97 ≤ v ∧ v ≤ 102 then some (v - 87).toUInt8
  else if 65 ≤ v ∧ v ≤ 70 then some (v - 55).toUInt8
  else none

def hexToBytesAux : List Char → ByteArray → Option ByteArray
  | [], acc => some acc
  | [_], _ => none
  | hi :: lo :: rest, acc =>
    match hexVal? hi, hexVal? lo with
    | some h, some l => hexToBytesAux rest (acc.push ((h <<< 4) ||| l))
    | _, _ => none

def hexToBytes? (s : String) : Option ByteArray :=
  hexToBytesAux s.toList ByteArray.empty

def hexChar (n : UInt8) : Char :=
  if n < 10 then Char.ofNat (48 + n.toNat) else Char.ofNat (87 + n.toNat)

def bytesToHex (b : ByteArray) : String :=
  String.ofList <| b.data.toList.flatMap fun (byte : UInt8) =>
    [hexChar (byte >>> 4), hexChar (byte &&& 0x0F)]

/-- Flip a single bit at byte offset `pos` (no-op if out of range). -/
def flipByte (b : ByteArray) (pos : Nat) : ByteArray :=
  if h : pos < b.size then
    b.set pos ((b[pos]'h) ^^^ 0x01) h
  else b

/-! ## Standard 32-Byte FIPS 205 `ADRS` -/

def adrsWotsHash  : UInt32 := 0
def adrsWotsPk    : UInt32 := 1
def adrsTree      : UInt32 := 2
def adrsForsTree  : UInt32 := 3
def adrsForsRoots : UInt32 := 4
def adrsWotsPrf   : UInt32 := 5
def adrsForsPrf   : UInt32 := 6

/-- Standard 32-byte FIPS 205 `ADRS` with big-endian fields. -/
structure Adrs where
  bytes : ByteArray
  deriving BEq, Inhabited

namespace Adrs

def zero : Adrs := ⟨ByteArray.mk (Array.replicate 32 0)⟩

@[inline] def setLayerAddress (a : Adrs) (layer : UInt32) : Adrs :=
  ⟨setU32BE a.bytes 0 layer⟩

@[inline] def setTreeAddress (a : Adrs) (tree : UInt64) : Adrs :=
  let b := a.bytes.set! 4 0
  let b := b.set! 5 0
  let b := b.set! 6 0
  let b := b.set! 7 0
  ⟨setU64BE b 8 tree⟩

@[inline] def setTypeAndClear (a : Adrs) (adrsType : UInt32) : Adrs :=
  let b := setU32BE a.bytes 16 adrsType
  let b := setU32BE b 20 0
  let b := setU32BE b 24 0
  ⟨setU32BE b 28 0⟩

@[inline] def setKeyPairAddress (a : Adrs) (kp : UInt32) : Adrs :=
  ⟨setU32BE a.bytes 20 kp⟩

@[inline] def getKeyPairAddress (a : Adrs) : UInt32 :=
  readU32BE a.bytes 20

@[inline] def setChainAddress (a : Adrs) (chain : UInt32) : Adrs :=
  ⟨setU32BE a.bytes 24 chain⟩

@[inline] def setTreeHeight (a : Adrs) (height : UInt32) : Adrs :=
  ⟨setU32BE a.bytes 24 height⟩

@[inline] def setHashAddress (a : Adrs) (hashIdx : UInt32) : Adrs :=
  ⟨setU32BE a.bytes 28 hashIdx⟩

@[inline] def setTreeIndex (a : Adrs) (idx : UInt32) : Adrs :=
  ⟨setU32BE a.bytes 28 idx⟩

@[inline] def getTreeIndex (a : Adrs) : UInt32 :=
  readU32BE a.bytes 28

end Adrs

/-! ## Generic FIPS 205 Tweakable Hash Interface & Algorithms 5–24 -/

/-- Tweakable hash suite parameterizing `SLH-DSA-BLAKE2b-256s` and `SLH-DSA-SHAKE-256s`. -/
structure SlhHash where
  f      : (pkSeed : ByteArray) → (adrs : ByteArray) → (m1 : ByteArray) → ByteArray
  h      : (pkSeed : ByteArray) → (adrs : ByteArray) → (left : ByteArray) → (right : ByteArray) → ByteArray
  tl     : (pkSeed : ByteArray) → (adrs : ByteArray) → (ml : ByteArray) → ByteArray
  prf    : (pkSeed : ByteArray) → (skSeed : ByteArray) → (adrs : ByteArray) → ByteArray
  prfMsg : (skPrf : ByteArray) → (optRand : ByteArray) → (msg : ByteArray) → ByteArray
  hMsg   : (r : ByteArray) → (pkSeed : ByteArray) → (pkRoot : ByteArray) → (msg : ByteArray) → ByteArray

/-- FIPS 205 Algorithm 5: `chain` (structurally recursive on `steps`). -/
def chain (hi : SlhHash) (x : ByteArray) (i : UInt32) (steps : Nat)
    (pkSeed : ByteArray) (adrs : Adrs) : ByteArray :=
  match steps with
  | 0 => x
  | s + 1 =>
    let adrs' := adrs.setHashAddress i
    let x' := hi.f pkSeed adrs'.bytes x
    chain hi x' (i + 1) s pkSeed adrs'

/-- Compute `base_2^4(M) || base_2^4(csum)` of length 67. -/
def wotsMessageDigits (msg : ByteArray) : Array UInt32 :=
  Id.run do
    let d1 := base2b msg lgW wotsLen1
    let mut csum : UInt32 := 0
    for i in [0:wotsLen1] do
      csum := csum + ((wParam - 1).toUInt32 - d1[i]!)
    let shift : UInt32 := ((8 - ((wotsLen2 * lgW) % 8)) % 8).toUInt32
    let csumShifted : UInt32 := csum <<< shift
    let csumBytes := (ByteArray.emptyWithCapacity 2).push (csumShifted >>> 8).toUInt8
      |>.push csumShifted.toUInt8
    let d2 := base2b csumBytes lgW wotsLen2
    return d1 ++ d2

/-- FIPS 205 Algorithm 6: `wots_pkGen`. -/
def wotsPkGen (hi : SlhHash) (skSeed pkSeed : ByteArray) (adrs : Adrs) : ByteArray :=
  Id.run do
    let kp := adrs.getKeyPairAddress
    let skAdrsBase := (adrs.setTypeAndClear adrsWotsPrf).setKeyPairAddress kp
    let mut tmp := ByteArray.emptyWithCapacity (wotsLen * nBytes)
    for i in [0:wotsLen] do
      let idx := i.toUInt32
      let skAdrs := skAdrsBase.setChainAddress idx
      let sk := hi.prf pkSeed skSeed skAdrs.bytes
      let hAdrs := adrs.setChainAddress idx
      tmp := tmp ++ chain hi sk 0 (wParam - 1) pkSeed hAdrs
    let pkAdrs := (adrs.setTypeAndClear adrsWotsPk).setKeyPairAddress kp
    return hi.tl pkSeed pkAdrs.bytes tmp

/-- FIPS 205 Algorithm 7: `wots_sign`. -/
def wotsSign (hi : SlhHash) (msg skSeed pkSeed : ByteArray) (adrs : Adrs) : ByteArray :=
  Id.run do
    let digits := wotsMessageDigits msg
    let kp := adrs.getKeyPairAddress
    let skAdrsBase := (adrs.setTypeAndClear adrsWotsPrf).setKeyPairAddress kp
    let mut sig := ByteArray.emptyWithCapacity sigWotsBytes
    for i in [0:wotsLen] do
      let idx := i.toUInt32
      let skAdrs := skAdrsBase.setChainAddress idx
      let sk := hi.prf pkSeed skSeed skAdrs.bytes
      let hAdrs := adrs.setChainAddress idx
      let steps := digits[i]!.toNat
      sig := sig ++ chain hi sk 0 steps pkSeed hAdrs
    return sig

/-- FIPS 205 Algorithm 8: `wots_pkFromSig`. -/
def wotsPkFromSig (hi : SlhHash) (sig msg pkSeed : ByteArray) (adrs : Adrs) : ByteArray :=
  Id.run do
    let digits := wotsMessageDigits msg
    let kp := adrs.getKeyPairAddress
    let mut tmp := ByteArray.emptyWithCapacity sigWotsBytes
    for i in [0:wotsLen] do
      let idx := i.toUInt32
      let hAdrs := adrs.setChainAddress idx
      let d := digits[i]!
      let sigI := sig.extract (i * nBytes) ((i + 1) * nBytes)
      tmp := tmp ++ chain hi sigI d ((wParam - 1) - d.toNat) pkSeed hAdrs
    let pkAdrs := (adrs.setTypeAndClear adrsWotsPk).setKeyPairAddress kp
    return hi.tl pkSeed pkAdrs.bytes tmp

/-- FIPS 205 Algorithm 9: `xmss_node` (structurally recursive on `z`). -/
def xmssNode (hi : SlhHash) (skSeed : ByteArray) (i : UInt32) :
    Nat → (pkSeed : ByteArray) → (adrs : Adrs) → ByteArray
  | 0, pkSeed, adrs =>
    let a := (adrs.setTypeAndClear adrsWotsHash).setKeyPairAddress i
    wotsPkGen hi skSeed pkSeed a
  | z + 1, pkSeed, adrs =>
    let lnode := xmssNode hi skSeed (2 * i) z pkSeed adrs
    let rnode := xmssNode hi skSeed (2 * i + 1) z pkSeed adrs
    let a := ((adrs.setTypeAndClear adrsTree).setTreeHeight (z + 1).toUInt32).setTreeIndex i
    hi.h pkSeed a.bytes lnode rnode

/-- FIPS 205 Algorithm 10: `xmss_sign`. -/
def xmssSign (hi : SlhHash) (msg skSeed : ByteArray) (idx : UInt32)
    (pkSeed : ByteArray) (adrs : Adrs) : ByteArray :=
  Id.run do
    let mut auth := ByteArray.emptyWithCapacity (treeHp * nBytes)
    for j in [0:treeHp] do
      let k := (idx >>> j.toUInt32) ^^^ 1
      auth := auth ++ xmssNode hi skSeed k j pkSeed adrs
    let wAdrs := (adrs.setTypeAndClear adrsWotsHash).setKeyPairAddress idx
    let wSig := wotsSign hi msg skSeed pkSeed wAdrs
    return wSig ++ auth

/-- FIPS 205 Algorithm 11: `xmss_pkFromSig`. -/
def xmssPkFromSig (hi : SlhHash) (idx : UInt32) (sigXmss msg pkSeed : ByteArray)
    (adrs : Adrs) : ByteArray :=
  Id.run do
    let wAdrs := (adrs.setTypeAndClear adrsWotsHash).setKeyPairAddress idx
    let mut node := wotsPkFromSig hi (sigXmss.extract 0 sigWotsBytes) msg pkSeed wAdrs
    let mut tAdrs := (adrs.setTypeAndClear adrsTree).setTreeIndex idx
    for k in [0:treeHp] do
      tAdrs := tAdrs.setTreeHeight (k + 1).toUInt32
      let aStart := sigWotsBytes + k * nBytes
      let authK := sigXmss.extract aStart (aStart + nBytes)
      let treeIdx := tAdrs.getTreeIndex
      if ((idx >>> k.toUInt32) &&& 1) == 0 then
        tAdrs := tAdrs.setTreeIndex (treeIdx / 2)
        node := hi.h pkSeed tAdrs.bytes node authK
      else
        tAdrs := tAdrs.setTreeIndex ((treeIdx - 1) / 2)
        node := hi.h pkSeed tAdrs.bytes authK node
    return node

/-- FIPS 205 Algorithm 12: `ht_sign`. -/
def htSign (hi : SlhHash) (msg skSeed pkSeed : ByteArray)
    (idxTreeInit : UInt64) (idxLeafInit : UInt32) : ByteArray :=
  Id.run do
    let mut idxTree := idxTreeInit
    let mut idxLeaf := idxLeafInit
    let mut adrs := Adrs.zero.setTreeAddress idxTree
    let sig0 := xmssSign hi msg skSeed idxLeaf pkSeed adrs
    let mut root := xmssPkFromSig hi idxLeaf sig0 msg pkSeed adrs
    let mut out := ByteArray.emptyWithCapacity sigHtBytes
    out := out ++ sig0
    let leafMask : UInt64 := ((1 : UInt64) <<< treeHp.toUInt64) - 1
    for j in [1:treeD] do
      idxLeaf := (idxTree &&& leafMask).toUInt32
      idxTree := idxTree >>> treeHp.toUInt64
      adrs := (adrs.setLayerAddress j.toUInt32).setTreeAddress idxTree
      let sigJ := xmssSign hi root skSeed idxLeaf pkSeed adrs
      out := out ++ sigJ
      if j < treeD - 1 then
        root := xmssPkFromSig hi idxLeaf sigJ root pkSeed adrs
    return out

/-- FIPS 205 Algorithm 13: `ht_verify`. -/
def htVerify (hi : SlhHash) (msg sigHt pkSeed : ByteArray)
    (idxTreeInit : UInt64) (idxLeafInit : UInt32) (pkRoot : ByteArray) : Bool :=
  Id.run do
    let mut idxTree := idxTreeInit
    let mut idxLeaf := idxLeafInit
    let mut adrs := Adrs.zero.setTreeAddress idxTree
    let mut node := xmssPkFromSig hi idxLeaf (sigHt.extract 0 sigXmssBytes) msg pkSeed adrs
    let leafMask : UInt64 := ((1 : UInt64) <<< treeHp.toUInt64) - 1
    for j in [1:treeD] do
      idxLeaf := (idxTree &&& leafMask).toUInt32
      idxTree := idxTree >>> treeHp.toUInt64
      adrs := (adrs.setLayerAddress j.toUInt32).setTreeAddress idxTree
      let start := j * sigXmssBytes
      node := xmssPkFromSig hi idxLeaf (sigHt.extract start (start + sigXmssBytes)) node pkSeed adrs
    return node == pkRoot

/-- FIPS 205 Algorithm 14: `fors_skGen`. -/
def forsSkGen (hi : SlhHash) (skSeed pkSeed : ByteArray) (adrs : Adrs) (idx : UInt32) : ByteArray :=
  let kp := adrs.getKeyPairAddress
  let skAdrs := ((adrs.setTypeAndClear adrsForsPrf).setKeyPairAddress kp).setTreeIndex idx
  hi.prf pkSeed skSeed skAdrs.bytes

/-- FIPS 205 Algorithm 15: `fors_node` (structurally recursive on `z`). -/
def forsNode (hi : SlhHash) (skSeed : ByteArray) (i : UInt32) :
    Nat → (pkSeed : ByteArray) → (adrs : Adrs) → ByteArray
  | 0, pkSeed, adrs =>
    let sk := forsSkGen hi skSeed pkSeed adrs i
    let a := (adrs.setTreeHeight 0).setTreeIndex i
    hi.f pkSeed a.bytes sk
  | z + 1, pkSeed, adrs =>
    let lnode := forsNode hi skSeed (2 * i) z pkSeed adrs
    let rnode := forsNode hi skSeed (2 * i + 1) z pkSeed adrs
    let a := (adrs.setTreeHeight (z + 1).toUInt32).setTreeIndex i
    hi.h pkSeed a.bytes lnode rnode

/-- FIPS 205 Algorithm 16: `fors_sign`. -/
def forsSign (hi : SlhHash) (md skSeed pkSeed : ByteArray) (adrs : Adrs) : ByteArray :=
  Id.run do
    let indices := base2b md forsA forsK
    let mut out := ByteArray.emptyWithCapacity sigForsBytes
    for i in [0:forsK] do
      let idx := indices[i]!
      let base := i.toUInt32 * ((1 : UInt32) <<< forsA.toUInt32)
      out := out ++ forsSkGen hi skSeed pkSeed adrs (base + idx)
      for j in [0:forsA] do
        let s := (idx >>> j.toUInt32) ^^^ 1
        let nodeIdx := i.toUInt32 * ((1 : UInt32) <<< (forsA - j).toUInt32) + s
        out := out ++ forsNode hi skSeed nodeIdx j pkSeed adrs
    return out

/-- FIPS 205 Algorithm 17: `fors_pkFromSig`. -/
def forsPkFromSig (hi : SlhHash) (sigFors md pkSeed : ByteArray) (adrs : Adrs) : ByteArray :=
  Id.run do
    let indices := base2b md forsA forsK
    let stride := (1 + forsA) * nBytes
    let mut roots := ByteArray.emptyWithCapacity (forsK * nBytes)
    for i in [0:forsK] do
      let idx := indices[i]!
      let pos := i * stride
      let sk := sigFors.extract pos (pos + nBytes)
      let mut a := (adrs.setTreeHeight 0).setTreeIndex (i.toUInt32 * ((1 : UInt32) <<< forsA.toUInt32) + idx)
      let mut node := hi.f pkSeed a.bytes sk
      for j in [0:forsA] do
        let aPos := pos + (1 + j) * nBytes
        let authJ := sigFors.extract aPos (aPos + nBytes)
        a := a.setTreeHeight (j + 1).toUInt32
        let treeIdx := a.getTreeIndex
        if ((idx >>> j.toUInt32) &&& 1) == 0 then
          a := a.setTreeIndex (treeIdx / 2)
          node := hi.h pkSeed a.bytes node authJ
        else
          a := a.setTreeIndex ((treeIdx - 1) / 2)
          node := hi.h pkSeed a.bytes authJ node
      roots := roots ++ node
    let pkAdrs := (adrs.setTypeAndClear adrsForsRoots).setKeyPairAddress adrs.getKeyPairAddress
    return hi.tl pkSeed pkAdrs.bytes roots

/-- FIPS 205 Algorithm 18: `slh_keygen_internal`. -/
def keygenInternal (hi : SlhHash) (skSeed skPrf pkSeed : ByteArray) : KeyPair :=
  let adrs := Adrs.zero.setLayerAddress (treeD - 1).toUInt32
  let pkRoot := xmssNode hi skSeed 0 treeHp pkSeed adrs
  let pk := pkSeed ++ pkRoot
  let sk := skSeed ++ skPrf ++ pkSeed ++ pkRoot
  ⟨sk, pk⟩

/-- FIPS 205 Algorithm 19: `slh_sign_internal`. -/
def signInternal (hi : SlhHash) (msg sk optRand : ByteArray) : ByteArray :=
  let skSeed := sk.extract 0 nBytes
  let skPrf  := sk.extract nBytes (2 * nBytes)
  let pkSeed := sk.extract (2 * nBytes) (3 * nBytes)
  let pkRoot := sk.extract (3 * nBytes) (4 * nBytes)
  let r := hi.prfMsg skPrf optRand msg
  let digest := hi.hMsg r pkSeed pkRoot msg
  let md := digest.extract 0 mdLen
  let idxTreeMask : UInt64 := ((1 : UInt64) <<< (treeH - treeHp).toUInt64) - 1
  let idxLeafMask : UInt64 := ((1 : UInt64) <<< treeHp.toUInt64) - 1
  let idxTree := (toIntBE digest mdLen idxTreeLen) &&& idxTreeMask
  let idxLeaf := ((toIntBE digest (mdLen + idxTreeLen) idxLeafLen) &&& idxLeafMask).toUInt32
  let adrs := ((Adrs.zero.setTreeAddress idxTree).setTypeAndClear adrsForsTree).setKeyPairAddress idxLeaf
  let sigFors := forsSign hi md skSeed pkSeed adrs
  let pkFors := forsPkFromSig hi sigFors md pkSeed adrs
  let sigHt := htSign hi pkFors skSeed pkSeed idxTree idxLeaf
  r ++ sigFors ++ sigHt

/-- FIPS 205 Algorithm 20: `slh_verify_internal`. -/
def verifyInternal (hi : SlhHash) (msg sig pk : ByteArray) : Bool :=
  if sig.size != sigBytes || pk.size != pkBytes then
    false
  else
    let pkSeed := pk.extract 0 nBytes
    let pkRoot := pk.extract nBytes pkBytes
    let r := sig.extract 0 nBytes
    let forsEnd := nBytes + sigForsBytes
    let sigFors := sig.extract nBytes forsEnd
    let sigHt := sig.extract forsEnd sigBytes
    let digest := hi.hMsg r pkSeed pkRoot msg
    let md := digest.extract 0 mdLen
    let idxTreeMask : UInt64 := ((1 : UInt64) <<< (treeH - treeHp).toUInt64) - 1
    let idxLeafMask : UInt64 := ((1 : UInt64) <<< treeHp.toUInt64) - 1
    let idxTree := (toIntBE digest mdLen idxTreeLen) &&& idxTreeMask
    let idxLeaf := ((toIntBE digest (mdLen + idxTreeLen) idxLeafLen) &&& idxLeafMask).toUInt32
    let adrs := ((Adrs.zero.setTreeAddress idxTree).setTypeAndClear adrsForsTree).setKeyPairAddress idxLeaf
    let pkFors := forsPkFromSig hi sigFors md pkSeed adrs
    htVerify hi pkFors sigHt pkSeed idxTree idxLeaf pkRoot

/-- Pure-mode signing with explicit `optRand`, optional fault-injection byte flip,
and **mandatory verify-after-sign self-check** aborting with `.faultDetected`. -/
def signPureWithOptRand (hi : SlhHash) (sk ctx msg optRand : ByteArray)
    (faultFlipByte? : Option Nat := none) : Except SignError ByteArray := do
  if sk.size != skBytes then throw (.invalidKeyLength sk.size)
  if optRand.size != nBytes then throw (.invalidOptRandLength optRand.size)
  let mPrime ← encodePureMessage ctx msg
  let rawSig := signInternal hi mPrime sk optRand
  let sig := match faultFlipByte? with
    | some pos => flipByte rawSig pos
    | none => rawSig
  let pk := sk.extract (2 * nBytes) skBytes
  if !verifyInternal hi mPrime sig pk then
    throw .faultDetected
  return sig

/-- Pure-mode deterministic signing (`optRand = PK.seed`, FIPS 205 Algorithm 22)
with verify-after-sign abort. -/
def signPureDeterministic (hi : SlhHash) (sk ctx msg : ByteArray) :
    Except SignError ByteArray :=
  if sk.size != skBytes then
    .error (.invalidKeyLength sk.size)
  else
    signPureWithOptRand hi sk ctx msg (sk.extract (2 * nBytes) (3 * nBytes))

/-- Pure-mode verification (FIPS 205 Algorithm 24). -/
def verifyPure (hi : SlhHash) (pk ctx msg sig : ByteArray) : Bool :=
  match encodePureMessage ctx msg with
  | .error _ => false
  | .ok mPrime => verifyInternal hi mPrime sig pk

end Ix.Crypto.BlackQuartz
