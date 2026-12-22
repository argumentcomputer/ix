import IxCC.Crypto.B2M16

/-! # Self-Hosted `BlackQuartz` (`F9 20` `SLH-DSA-BLAKE2b-256s`) Verifier

Pure, total, `@[no_rc]`-friendly Lean verifier implementing FIPS 205
`SLH-DSA-BLAKE2b-256s` (`F9 20 [0x01, 0x00] || sig[29792]`, `64 B` public key)
bit-for-bit against `Ix.Crypto.BlackQuartz.Blake2b256s` and `Envelope`,
using `IxCC.Crypto.B2M16` with zero root `Ix` imports, zero `BLAKE3`,
zero JSON, zero `partial`, and zero `unsafe`. -/

set_option autoImplicit false

namespace IxCC.Verifiers.BlackQuartzVerify

open IxCC.Crypto.B2M16

/-! ## FIPS 205 `256s` Parameter Constants -/

def nBytes : Nat := 32
def treeH : Nat := 64
def treeD : Nat := 8
def treeHp : Nat := 8
def forsA : Nat := 14
def forsK : Nat := 22
def lgW : Nat := 4
def wParam : Nat := 16
def wotsLen1 : Nat := 64
def wotsLen2 : Nat := 3
def wotsLen : Nat := 67

def mdLen : Nat := (forsK * forsA + 7) / 8        -- 39
def idxTreeLen : Nat := (treeH - treeHp + 7) / 8  -- 7
def idxLeafLen : Nat := (treeHp + 7) / 8          -- 1
def mBytes : Nat := mdLen + idxTreeLen + idxLeafLen -- 47

def pkBytes : Nat := 2 * nBytes                   -- 64
def sigWotsBytes : Nat := wotsLen * nBytes        -- 2144
def sigForsBytes : Nat := forsK * (1 + forsA) * nBytes -- 10560
def sigXmssBytes : Nat := (wotsLen + treeHp) * nBytes  -- 2400
def sigHtBytes : Nat := treeD * sigXmssBytes      -- 19200
def sigBytes : Nat := nBytes + sigForsBytes + sigHtBytes -- 29792
def maxContextBytes : Nat := 255

def f920HeaderBytes : Nat := 4
def f920EnvelopeBytes : Nat := f920HeaderBytes + sigBytes -- 29796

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
    sigWotsBytes = 2144 ∧
    sigForsBytes = 10560 ∧
    sigXmssBytes = 2400 ∧
    sigHtBytes = 19200 ∧
    sigBytes = 29792 ∧
    f920EnvelopeBytes = 29796 := by
  decide

/-! ## Frozen `personal` Tags (Bit-Identical to `Ix.Crypto.Blake2b512.DomainTag.slhDsa*`) -/

def persSlhF : ByteArray :=
  ByteArray.mk #[0x69, 0x78, 0x2f, 0x73, 0x6c, 0x68, 0x2f, 0x66,
                 0x2f, 0x76, 0x31, 0x00, 0x00, 0x00, 0x00, 0x00]

def persSlhH : ByteArray :=
  ByteArray.mk #[0x69, 0x78, 0x2f, 0x73, 0x6c, 0x68, 0x2f, 0x68,
                 0x2f, 0x76, 0x31, 0x00, 0x00, 0x00, 0x00, 0x00]

def persSlhTl : ByteArray :=
  ByteArray.mk #[0x69, 0x78, 0x2f, 0x73, 0x6c, 0x68, 0x2f, 0x74,
                 0x6c, 0x2f, 0x76, 0x31, 0x00, 0x00, 0x00, 0x00]

def persSlhHmsg : ByteArray :=
  ByteArray.mk #[0x69, 0x78, 0x2f, 0x73, 0x6c, 0x68, 0x2f, 0x68,
                 0x6d, 0x73, 0x67, 0x2f, 0x76, 0x31, 0x00, 0x00]

def initF : Digest64 := initState 64 0 ByteArray.empty persSlhF
def initH : Digest64 := initState 64 0 ByteArray.empty persSlhH
def initTl : Digest64 := initState 64 0 ByteArray.empty persSlhTl
def initHmsg : Digest64 := initState 64 0 ByteArray.empty persSlhHmsg

@[inline] private def truncN (d : Digest64) : ByteArray :=
  d.toBytes.extract 0 nBytes

@[inline] private def truncM (d : Digest64) : ByteArray :=
  d.toBytes.extract 0 mBytes

@[inline] def tweakF (pkSeed adrs m1 : ByteArray) : ByteArray :=
  truncN (hashWithInit initF (pkSeed ++ adrs ++ m1))

@[inline] def tweakH (pkSeed adrs left right : ByteArray) : ByteArray :=
  truncN (hashWithInit initH (pkSeed ++ adrs ++ left ++ right))

@[inline] def tweakTl (pkSeed adrs ml : ByteArray) : ByteArray :=
  truncN (hashWithInit initTl (pkSeed ++ adrs ++ ml))

@[inline] def tweakHmsg (r pkSeed pkRoot msg : ByteArray) : ByteArray :=
  truncM (hashWithInit initHmsg (r ++ pkSeed ++ pkRoot ++ msg))

/-! ## `F9 20 [0x01, 0x00]` Envelope Codec -/

def f920Header : ByteArray :=
  ByteArray.mk #[0xF9, 0x20, 0x01, 0x00]

theorem f920Header_size : f920Header.size = f920HeaderBytes := rfl

inductive EnvelopeError where
  | truncatedHeader (available : Nat)
  | invalidTag (b0 b1 : UInt8)
  | invalidVersion (major minor : UInt8)
  | truncatedPayload (available : Nat)
  | trailingBytes (extra : Nat)
  deriving BEq, DecidableEq, Repr

/-- Encode a raw `29,792 B` `SLH-DSA-BLAKE2b-256s` signature as `F9 20 [0x01, 0x00] || sig`. -/
def encodeF920Envelope (sig : ByteArray) : Except EnvelopeError ByteArray :=
  if sig.size < sigBytes then
    .error (.truncatedPayload sig.size)
  else if sig.size > sigBytes then
    .error (.trailingBytes (sig.size - sigBytes))
  else
    .ok (f920Header ++ sig)

/-- Strictly decode a `29,796 B` `F9 20 [0x01, 0x00]` signature envelope. -/
def decodeF920Envelope (bytes : ByteArray) : Except EnvelopeError ByteArray :=
  if h : bytes.size < f920HeaderBytes then
    .error (.truncatedHeader bytes.size)
  else
    let b0 := bytes[0]'(by unfold f920HeaderBytes at h; omega)
    let b1 := bytes[1]'(by unfold f920HeaderBytes at h; omega)
    let b2 := bytes[2]'(by unfold f920HeaderBytes at h; omega)
    let b3 := bytes[3]'(by unfold f920HeaderBytes at h; omega)
    if b0 != 0xF9 || b1 != 0x20 then
      .error (.invalidTag b0 b1)
    else if b2 != 0x01 || b3 != 0x00 then
      .error (.invalidVersion b2 b3)
    else
      let payloadLen := bytes.size - f920HeaderBytes
      if payloadLen < sigBytes then
        .error (.truncatedPayload payloadLen)
      else if payloadLen > sigBytes then
        .error (.trailingBytes (payloadLen - sigBytes))
      else
        .ok (bytes.extract f920HeaderBytes bytes.size)

private theorem f920Header_append_get (sig : ByteArray) (i : Nat) (hi : i < 4) :
    (f920Header ++ sig)[i]'(by rw [ByteArray.size_append, f920Header_size]; unfold f920HeaderBytes; omega) =
      f920Header[i]'(by rw [f920Header_size]; exact hi) :=
  ByteArray.getElem_append_left (by rw [f920Header_size]; exact hi)

theorem encodeF920Envelope_size {sig env : ByteArray}
    (h : encodeF920Envelope sig = .ok env) : env.size = f920EnvelopeBytes := by
  unfold encodeF920Envelope at h
  split at h
  · cases h
  · split at h
    · cases h
    · have hsz : sig.size = sigBytes := by omega
      cases h
      rw [ByteArray.size_append, f920Header_size, hsz]
      rfl

theorem decodeF920Envelope_encodeF920Envelope {sig env : ByteArray}
    (henc : encodeF920Envelope sig = .ok env) :
    decodeF920Envelope env = .ok sig := by
  unfold encodeF920Envelope at henc
  split at henc
  · cases henc
  · split at henc
    · cases henc
    · have hsz : sig.size = sigBytes := by omega
      cases henc
      unfold decodeF920Envelope
      have htot : (f920Header ++ sig).size = f920EnvelopeBytes := by
        rw [ByteArray.size_append, f920Header_size, hsz]; rfl
      have hnotlt : ¬ (f920Header ++ sig).size < f920HeaderBytes := by
        rw [htot]; decide
      have g0 : (f920Header ++ sig)[0]'(by rw [htot]; decide) = 0xF9 :=
        (f920Header_append_get sig 0 (by decide)).trans rfl
      have g1 : (f920Header ++ sig)[1]'(by rw [htot]; decide) = 0x20 :=
        (f920Header_append_get sig 1 (by decide)).trans rfl
      have g2 : (f920Header ++ sig)[2]'(by rw [htot]; decide) = 0x01 :=
        (f920Header_append_get sig 2 (by decide)).trans rfl
      have g3 : (f920Header ++ sig)[3]'(by rw [htot]; decide) = 0x00 :=
        (f920Header_append_get sig 3 (by decide)).trans rfl
      have hext : (f920Header ++ sig).extract f920HeaderBytes (f920Header ++ sig).size = sig := by
        apply ByteArray.ext
        rw [ByteArray.data_extract, ByteArray.size_append, ByteArray.data_append]
        have hf : f920Header.data.size = f920HeaderBytes := f920Header_size
        rw [show f920HeaderBytes = f920Header.data.size from hf.symm,
            show sig.size = sig.data.size from rfl,
            show f920Header.size = f920Header.data.size from rfl,
            Array.extract_append_right]
        simp
      simp only [hnotlt, ↓reduceDIte, g0, g1, g2, g3, bne_self_eq_false, Bool.or_self,
        Bool.false_eq_true, ↓reduceIte]
      have hpay : (f920Header ++ sig).size - f920HeaderBytes = sigBytes := by
        rw [htot]; decide
      rw [hpay, hext]
      simp

theorem decodeF920Envelope_rejects_truncated {bs : ByteArray} (h : bs.size < f920HeaderBytes) :
    decodeF920Envelope bs = .error (.truncatedHeader bs.size) := by
  unfold decodeF920Envelope; simp [h]

theorem decodeF920Envelope_rejects_bad_tag {bs : ByteArray} (h : f920HeaderBytes ≤ bs.size)
    (htag : bs[0]'(by unfold f920HeaderBytes at h; omega) ≠ 0xF9 ∨
            bs[1]'(by unfold f920HeaderBytes at h; omega) ≠ 0x20) :
    (decodeF920Envelope bs).isOk = false := by
  unfold decodeF920Envelope
  have hnot : ¬ bs.size < f920HeaderBytes := Nat.not_lt.mpr h
  simp only [hnot, ↓reduceDIte]
  rcases htag with h0 | h1
  · have hb : (bs[0]'(by unfold f920HeaderBytes at h; omega) != 0xF9) = true := by simp [bne, h0]
    simp [hb, Except.isOk, Except.toBool]
  · have hb : (bs[1]'(by unfold f920HeaderBytes at h; omega) != 0x20) = true := by simp [bne, h1]
    simp [hb, Except.isOk, Except.toBool]

theorem decodeF920Envelope_rejects_bad_version {bs : ByteArray} (h : f920HeaderBytes ≤ bs.size)
    (h0 : bs[0]'(by unfold f920HeaderBytes at h; omega) = 0xF9)
    (h1 : bs[1]'(by unfold f920HeaderBytes at h; omega) = 0x20)
    (hver : bs[2]'(by unfold f920HeaderBytes at h; omega) ≠ 0x01 ∨
            bs[3]'(by unfold f920HeaderBytes at h; omega) ≠ 0x00) :
    (decodeF920Envelope bs).isOk = false := by
  unfold decodeF920Envelope
  have hnot : ¬ bs.size < f920HeaderBytes := Nat.not_lt.mpr h
  simp only [hnot, ↓reduceDIte, h0, h1, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  rcases hver with h2 | h3
  · have hb : (bs[2]'(by unfold f920HeaderBytes at h; omega) != 0x01) = true := by simp [bne, h2]
    simp [hb, Except.isOk, Except.toBool]
  · have hb : (bs[3]'(by unfold f920HeaderBytes at h; omega) != 0x00) = true := by simp [bne, h3]
    simp [hb, Except.isOk, Except.toBool]

theorem decodeF920Envelope_rejects_trailing {bs : ByteArray} (h : f920EnvelopeBytes < bs.size) :
    (decodeF920Envelope bs).isOk = false := by
  unfold decodeF920Envelope
  have hnot : ¬ bs.size < f920HeaderBytes := by unfold f920EnvelopeBytes f920HeaderBytes sigBytes at *; omega
  simp only [hnot, ↓reduceDIte]
  split
  · rfl
  · split
    · rfl
    · have hgt : bs.size - f920HeaderBytes > sigBytes := by
        unfold f920EnvelopeBytes f920HeaderBytes sigBytes at *; omega
      have hnlt : ¬ bs.size - f920HeaderBytes < sigBytes := by omega
      simp [hnlt, hgt, Except.isOk, Except.toBool]

/-! ## FIPS 205 Helpers, `ADRS`, and Algorithms 5–24 (Verify Path) -/

@[inline] private def byteAt (b : ByteArray) (i : Nat) : UInt8 :=
  if h : i < b.size then b[i]'h else 0

@[inline] private def readU32BE (b : ByteArray) (off : Nat) : UInt32 :=
  ((byteAt b off).toUInt32 <<< 24)
    ||| ((byteAt b (off + 1)).toUInt32 <<< 16)
    ||| ((byteAt b (off + 2)).toUInt32 <<< 8)
    ||| (byteAt b (off + 3)).toUInt32

@[inline] private def setU32BE (b : ByteArray) (off : Nat) (x : UInt32) : ByteArray :=
  let b := b.set! off (x >>> 24).toUInt8
  let b := b.set! (off + 1) (x >>> 16).toUInt8
  let b := b.set! (off + 2) (x >>> 8).toUInt8
  b.set! (off + 3) x.toUInt8

@[inline] private def setU64BE (b : ByteArray) (off : Nat) (x : UInt64) : ByteArray :=
  let b := b.set! off (x >>> 56).toUInt8
  let b := b.set! (off + 1) (x >>> 48).toUInt8
  let b := b.set! (off + 2) (x >>> 40).toUInt8
  let b := b.set! (off + 3) (x >>> 32).toUInt8
  let b := b.set! (off + 4) (x >>> 24).toUInt8
  let b := b.set! (off + 5) (x >>> 16).toUInt8
  let b := b.set! (off + 6) (x >>> 8).toUInt8
  b.set! (off + 7) x.toUInt8

private def toIntBEAux (b : ByteArray) (off : Nat) : Nat → Nat → UInt64 → UInt64
  | 0, _, acc => acc
  | k + 1, i, acc => toIntBEAux b off k (i + 1) ((acc <<< 8) ||| (byteAt b (off + i)).toUInt64)

private def toIntBE (b : ByteArray) (off len : Nat) : UInt64 :=
  toIntBEAux b off len 0 0

private def base2bLoadAux (x : ByteArray) : Nat → Nat → Nat → UInt64 → Nat × Nat × UInt64
  | 0, inIdx, bits, total => (inIdx, bits, total)
  | k + 1, inIdx, bits, total =>
    base2bLoadAux x k (inIdx + 1) (bits + 8) ((total <<< 8) ||| (byteAt x inIdx).toUInt64)

private def base2bLoop (x : ByteArray) (b : Nat) (mask : UInt64) :
    Nat → Nat → Nat → UInt64 → Array UInt32 → Array UInt32
  | 0, _, _, _, out => out
  | k + 1, inIdx, bits, total, out =>
    let need := if bits < b then (b - bits + 7) / 8 else 0
    let (inIdx', bits', total') := base2bLoadAux x need inIdx bits total
    let bits'' := bits' - b
    let digit : UInt32 := ((total' >>> bits''.toUInt64) &&& mask).toUInt32
    let keepMask : UInt64 := if bits'' == 0 then 0 else ((1 : UInt64) <<< bits''.toUInt64) - 1
    base2bLoop x b mask k inIdx' bits'' (total' &&& keepMask) (out.push digit)

/-- FIPS 205 Algorithm 4: `base_2^b(x, b, outLen)` MSB-first for `b ∈ {4, 14}`. -/
def base2b (x : ByteArray) (b outLen : Nat) : Array UInt32 :=
  let mask : UInt64 := ((1 : UInt64) <<< b.toUInt64) - 1
  base2bLoop x b mask outLen 0 0 0 (Array.emptyWithCapacity outLen)

private def adrsWotsPk : UInt32 := 1
private def adrsTree : UInt32 := 2
private def adrsForsTree : UInt32 := 3
private def adrsForsRoots : UInt32 := 4
private def adrsWotsHash : UInt32 := 0

structure Adrs where
  bytes : ByteArray
  deriving BEq, Inhabited

namespace Adrs

def zero : Adrs := ⟨ByteArray.mk (Array.replicate 32 0)⟩

@[inline] def setLayerAddress (a : Adrs) (layer : UInt32) : Adrs :=
  ⟨setU32BE a.bytes 0 layer⟩

@[inline] def setTreeAddress (a : Adrs) (tree : UInt64) : Adrs :=
  let b := (((a.bytes.set! 4 0).set! 5 0).set! 6 0).set! 7 0
  ⟨setU64BE b 8 tree⟩

@[inline] def setTypeAndClear (a : Adrs) (t : UInt32) : Adrs :=
  let b := setU32BE a.bytes 16 t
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

/-- FIPS 205 Algorithm 5: `chain` (structurally recursive on `steps`). -/
def chain (x : ByteArray) (i : UInt32) (steps : Nat) (pkSeed : ByteArray) (adrs : Adrs) :
    ByteArray :=
  match steps with
  | 0 => x
  | s + 1 =>
    let adrs' := adrs.setHashAddress i
    chain (tweakF pkSeed adrs'.bytes x) (i + 1) s pkSeed adrs'

private def csumLoop (d1 : Array UInt32) : Nat → Nat → UInt32 → UInt32
  | 0, _, acc => acc
  | k + 1, i, acc =>
    csumLoop d1 k (i + 1) (acc + ((wParam - 1).toUInt32 - d1.getD i 0))

/-- Compute `base_2^4(M) || base_2^4(csum)` of length 67. -/
def wotsMessageDigits (msg : ByteArray) : Array UInt32 :=
  let d1 := base2b msg lgW wotsLen1
  let csum := csumLoop d1 wotsLen1 0 0
  let shift : UInt32 := ((8 - ((wotsLen2 * lgW) % 8)) % 8).toUInt32
  let csumShifted : UInt32 := csum <<< shift
  let csumBytes := ((ByteArray.emptyWithCapacity 2).push (csumShifted >>> 8).toUInt8).push
    csumShifted.toUInt8
  d1 ++ base2b csumBytes lgW wotsLen2

private def wotsPkLoop (sig pkSeed : ByteArray) (adrs : Adrs) (digits : Array UInt32) :
    Nat → Nat → ByteArray → ByteArray
  | 0, _, acc => acc
  | k + 1, i, acc =>
    let hAdrs := adrs.setChainAddress i.toUInt32
    let d := digits.getD i 0
    let sigI := sig.extract (i * nBytes) ((i + 1) * nBytes)
    wotsPkLoop sig pkSeed adrs digits k (i + 1) (acc ++ chain sigI d ((wParam - 1) - d.toNat) pkSeed hAdrs)

/-- FIPS 205 Algorithm 8: `wots_pkFromSig`. -/
def wotsPkFromSig (sig msg pkSeed : ByteArray) (adrs : Adrs) : ByteArray :=
  let digits := wotsMessageDigits msg
  let kp := adrs.getKeyPairAddress
  let tmp := wotsPkLoop sig pkSeed adrs digits wotsLen 0 (ByteArray.emptyWithCapacity sigWotsBytes)
  let pkAdrs := (adrs.setTypeAndClear adrsWotsPk).setKeyPairAddress kp
  tweakTl pkSeed pkAdrs.bytes tmp

private def xmssAuthLoop (sigXmss pkSeed : ByteArray) (idx : UInt32) :
    Nat → Nat → Adrs → ByteArray → ByteArray
  | 0, _, _, node => node
  | r + 1, k, tAdrs, node =>
    let tAdrs := tAdrs.setTreeHeight (k + 1).toUInt32
    let aStart := sigWotsBytes + k * nBytes
    let authK := sigXmss.extract aStart (aStart + nBytes)
    let treeIdx := tAdrs.getTreeIndex
    if ((idx >>> k.toUInt32) &&& 1) == 0 then
      let tAdrs := tAdrs.setTreeIndex (treeIdx / 2)
      xmssAuthLoop sigXmss pkSeed idx r (k + 1) tAdrs (tweakH pkSeed tAdrs.bytes node authK)
    else
      let tAdrs := tAdrs.setTreeIndex ((treeIdx - 1) / 2)
      xmssAuthLoop sigXmss pkSeed idx r (k + 1) tAdrs (tweakH pkSeed tAdrs.bytes authK node)

/-- FIPS 205 Algorithm 11: `xmss_pkFromSig`. -/
def xmssPkFromSig (idx : UInt32) (sigXmss msg pkSeed : ByteArray) (adrs : Adrs) : ByteArray :=
  let wAdrs := (adrs.setTypeAndClear adrsWotsHash).setKeyPairAddress idx
  let node0 := wotsPkFromSig (sigXmss.extract 0 sigWotsBytes) msg pkSeed wAdrs
  let tAdrs := (adrs.setTypeAndClear adrsTree).setTreeIndex idx
  xmssAuthLoop sigXmss pkSeed idx treeHp 0 tAdrs node0

private def htLoop (sigHt pkSeed : ByteArray) (leafMask : UInt64) :
    Nat → Nat → UInt64 → ByteArray → ByteArray
  | 0, _, _, node => node
  | r + 1, j, idxTree, node =>
    let idxLeaf := (idxTree &&& leafMask).toUInt32
    let idxTree' := idxTree >>> treeHp.toUInt64
    let adrs := (Adrs.zero.setLayerAddress j.toUInt32).setTreeAddress idxTree'
    let sigJ := sigHt.extract (j * sigXmssBytes) ((j + 1) * sigXmssBytes)
    htLoop sigHt pkSeed leafMask r (j + 1) idxTree' (xmssPkFromSig idxLeaf sigJ node pkSeed adrs)

/-- FIPS 205 Algorithm 13: `ht_verify`. -/
def htVerify (msg sigHt pkSeed : ByteArray) (idxTreeInit : UInt64) (idxLeafInit : UInt32)
    (pkRoot : ByteArray) : Bool :=
  let adrs0 := Adrs.zero.setTreeAddress idxTreeInit
  let node0 := xmssPkFromSig idxLeafInit (sigHt.extract 0 sigXmssBytes) msg pkSeed adrs0
  let leafMask : UInt64 := ((1 : UInt64) <<< treeHp.toUInt64) - 1
  let root := htLoop sigHt pkSeed leafMask (treeD - 1) 1 idxTreeInit node0
  root == pkRoot

private def forsAuthLoop (sigFors pkSeed : ByteArray) (pos : Nat) (idx : UInt32) :
    Nat → Nat → Adrs → ByteArray → ByteArray
  | 0, _, _, node => node
  | r + 1, j, a, node =>
    let aPos := pos + (1 + j) * nBytes
    let authJ := sigFors.extract aPos (aPos + nBytes)
    let a := a.setTreeHeight (j + 1).toUInt32
    let treeIdx := a.getTreeIndex
    if ((idx >>> j.toUInt32) &&& 1) == 0 then
      let a := a.setTreeIndex (treeIdx / 2)
      forsAuthLoop sigFors pkSeed pos idx r (j + 1) a (tweakH pkSeed a.bytes node authJ)
    else
      let a := a.setTreeIndex ((treeIdx - 1) / 2)
      forsAuthLoop sigFors pkSeed pos idx r (j + 1) a (tweakH pkSeed a.bytes authJ node)

private def forsTreesLoop (sigFors pkSeed : ByteArray) (adrs : Adrs) (indices : Array UInt32) :
    Nat → Nat → ByteArray → ByteArray
  | 0, _, roots => roots
  | r + 1, i, roots =>
    let stride := (1 + forsA) * nBytes
    let idx := indices.getD i 0
    let pos := i * stride
    let sk := sigFors.extract pos (pos + nBytes)
    let a0 := (adrs.setTreeHeight 0).setTreeIndex (i.toUInt32 * ((1 : UInt32) <<< forsA.toUInt32) + idx)
    let leaf := tweakF pkSeed a0.bytes sk
    let rootI := forsAuthLoop sigFors pkSeed pos idx forsA 0 a0 leaf
    forsTreesLoop sigFors pkSeed adrs indices r (i + 1) (roots ++ rootI)

/-- FIPS 205 Algorithm 17: `fors_pkFromSig`. -/
def forsPkFromSig (sigFors md pkSeed : ByteArray) (adrs : Adrs) : ByteArray :=
  let indices := base2b md forsA forsK
  let roots := forsTreesLoop sigFors pkSeed adrs indices forsK 0 (ByteArray.emptyWithCapacity (forsK * nBytes))
  let pkAdrs := (adrs.setTypeAndClear adrsForsRoots).setKeyPairAddress adrs.getKeyPairAddress
  tweakTl pkSeed pkAdrs.bytes roots

/-- FIPS 205 Algorithm 20: `slh_verify_internal`. -/
def verifyInternal (msg sig pk : ByteArray) : Bool :=
  if sig.size != sigBytes || pk.size != pkBytes then
    false
  else
    let pkSeed := pk.extract 0 nBytes
    let pkRoot := pk.extract nBytes pkBytes
    let r := sig.extract 0 nBytes
    let forsEnd := nBytes + sigForsBytes
    let sigFors := sig.extract nBytes forsEnd
    let sigHt := sig.extract forsEnd sigBytes
    let digest := tweakHmsg r pkSeed pkRoot msg
    let md := digest.extract 0 mdLen
    let idxTreeMask : UInt64 := ((1 : UInt64) <<< (treeH - treeHp).toUInt64) - 1
    let idxLeafMask : UInt64 := ((1 : UInt64) <<< treeHp.toUInt64) - 1
    let idxTree := (toIntBE digest mdLen idxTreeLen) &&& idxTreeMask
    let idxLeaf := ((toIntBE digest (mdLen + idxTreeLen) idxLeafLen) &&& idxLeafMask).toUInt32
    let adrs := ((Adrs.zero.setTreeAddress idxTree).setTypeAndClear adrsForsTree).setKeyPairAddress idxLeaf
    let pkFors := forsPkFromSig sigFors md pkSeed adrs
    htVerify pkFors sigHt pkSeed idxTree idxLeaf pkRoot

/-- Pure-mode verification (FIPS 205 Algorithm 24, `ctx.size ≤ 255`). -/
def verifyPure (pk ctx msg sig : ByteArray) : Bool :=
  if ctx.size > maxContextBytes then
    false
  else
    let hdr := ((ByteArray.emptyWithCapacity (2 + ctx.size + msg.size)).push 0x00).push ctx.size.toUInt8
    verifyInternal (hdr ++ ctx ++ msg) sig pk

/-- End-to-end `F9 20 [0x01, 0x00]` envelope + FIPS 205 `SLH-DSA-BLAKE2b-256s` verifier. -/
def verifyF920Envelope (pk ctx msg envBytes : ByteArray) : Bool :=
  match decodeF920Envelope envBytes with
  | .error _ => false
  | .ok sig => verifyPure pk ctx msg sig

/-! ## Soundness & Fail-Closed Rejection Theorems -/

theorem verifyInternal_rejects_bad_pk {msg sig pk : ByteArray} (h : pk.size ≠ pkBytes) :
    verifyInternal msg sig pk = false := by
  unfold verifyInternal
  have hb : (pk.size != pkBytes) = true := by simp [bne, h]
  simp [hb]

theorem verifyInternal_rejects_bad_sig {msg sig pk : ByteArray} (h : sig.size ≠ sigBytes) :
    verifyInternal msg sig pk = false := by
  unfold verifyInternal
  have hb : (sig.size != sigBytes) = true := by simp [bne, h]
  simp [hb]

theorem verifyPure_rejects_ctx_too_long {pk ctx msg sig : ByteArray} (h : ctx.size > maxContextBytes) :
    verifyPure pk ctx msg sig = false := by
  unfold verifyPure; simp [h]

theorem verifyF920Envelope_implies_valid_envelope {pk ctx msg envBytes : ByteArray}
    (h : verifyF920Envelope pk ctx msg envBytes = true) :
    ∃ sig, decodeF920Envelope envBytes = .ok sig ∧
      envBytes.size = f920EnvelopeBytes ∧
      sig.size = sigBytes ∧
      pk.size = pkBytes ∧
      ctx.size ≤ maxContextBytes := by
  unfold verifyF920Envelope at h
  cases hd : decodeF920Envelope envBytes with
  | error _ => simp [hd] at h
  | ok sig =>
    simp only [hd] at h
    have hctx : ctx.size ≤ maxContextBytes := by
      by_cases hle : ctx.size ≤ maxContextBytes
      · exact hle
      · rw [verifyPure_rejects_ctx_too_long (pk := pk) (msg := msg) (sig := sig) (by omega)] at h
        cases h
    have hpk : pk.size = pkBytes := by
      cases Decidable.em (pk.size = pkBytes) with
      | inl heq => exact heq
      | inr hne =>
        unfold verifyPure at h
        simp only [Nat.not_lt.mpr hctx, ↓reduceIte] at h
        rw [verifyInternal_rejects_bad_pk hne] at h; cases h
    have hsig : sig.size = sigBytes := by
      cases Decidable.em (sig.size = sigBytes) with
      | inl heq => exact heq
      | inr hne =>
        unfold verifyPure at h
        simp only [Nat.not_lt.mpr hctx, ↓reduceIte] at h
        rw [verifyInternal_rejects_bad_sig hne] at h; cases h
    have henv : envBytes.size = f920EnvelopeBytes := by
      unfold decodeF920Envelope at hd
      split at hd
      · cases hd
      · dsimp only at hd
        split at hd
        · cases hd
        · split at hd
          · cases hd
          · split at hd
            · cases hd
            · split at hd
              · cases hd
              · unfold f920EnvelopeBytes f920HeaderBytes sigBytes at *; omega
    exact ⟨sig, rfl, henv, hsig, hpk, hctx⟩

end IxCC.Verifiers.BlackQuartzVerify
