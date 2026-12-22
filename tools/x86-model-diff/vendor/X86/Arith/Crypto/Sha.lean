-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Arith.Crypto.Words
public import X86.Arith.Lanes
public import X86.Syntax.Simd

/-! SHA-1, SHA-256 and SHA-512, FIPS 180-4. -/

@[expose] public section
namespace X86.Insn

variable {w : Nat}

/-! SHA-1. The first word of a register is in the highest lane. -/

def Sha1Stage.mix (x y z : Bits 32) : Sha1Stage → Bits 32
  | .first => selectBits x y z
  | .third => majority x y z
  | .second | .fourth => x ^^^ y ^^^ z

def Sha1Stage.constant : Sha1Stage → Bits 32
  | .first => 0x5A827999#32
  | .second => 0x6ED9EBA1#32
  | .third => 0x8F1BBCDC#32
  | .fourth => 0xCA62C1D6#32

structure Sha1State where
  (a b c d e : Bits 32)

def Sha1.round (stage : Sha1Stage) (s : Sha1State) (word : Bits 32) : Sha1State :=
  { a := rotateLeft 5 s.a + stage.mix s.b s.c s.d + s.e + stage.constant + word
    b := s.a, c := rotateLeft 30 s.b, d := s.c, e := s.d }

/-- The variable `e` is already added to the first word. -/
def Sha1.fourRounds (stage : Sha1Stage) (abcd words : Bits 128) : Bits 128 :=
  let start : Sha1State := ⟨abcd.lane 32 3, abcd.lane 32 2, abcd.lane 32 1, abcd.lane 32 0, 0#32⟩
  let s := ([3, 2, 1, 0].map (words.lane 32)).foldl (Sha1.round stage) start
  Bits.ofList 128 [s.d, s.c, s.b, s.a]

/-- Add to the first word the `e` that four rounds from `abcd` leave. -/
def Sha1.addNextE (abcd words : Bits 128) : Bits 128 :=
  setLanes words [(3, words.lane 32 3 + rotateLeft 30 (abcd.lane 32 3))]

/-- `msg1` combines the words 16 and 14 places back; `msg2` brings in the word 3 places back. -/
def Sha1.schedule (old src : Bits 128) : ScheduleStep → Bits 128
  | .msg1 => old ^^^ Bits.slice (old ++ src) 64 128
  | .msg2 =>
    let next (window : Bits 128) (x : Bits 32) := rotateLeft 1 (x ^^^ window.lane 32 1)
    reverseLanes 32 (recurrence next (reverseLanes 32 src) (reverseLanes 32 old))

/-! SHA-2. The first message word of a register is in the lowest lane. -/

/-- A variant of SHA-2: the functions that depend on the word size. -/
structure Sha2 (w : Nat) where
  (bigSigma0 bigSigma1 smallSigma0 smallSigma1 : Bits w → Bits w)

def sha256 : Sha2 32 :=
  { bigSigma0 := xorRightRotations [2, 13, 22]
    bigSigma1 := xorRightRotations [6, 11, 25]
    smallSigma0 := fun x => xorRightRotations [7, 18] x ^^^ (x >>> 3)
    smallSigma1 := fun x => xorRightRotations [17, 19] x ^^^ (x >>> 10) }

def sha512 : Sha2 64 :=
  { bigSigma0 := xorRightRotations [28, 34, 39]
    bigSigma1 := xorRightRotations [14, 18, 41]
    smallSigma0 := fun x => xorRightRotations [1, 8] x ^^^ (x >>> 7)
    smallSigma1 := fun x => xorRightRotations [19, 61] x ^^^ (x >>> 6) }

/-- The round constant is already added to `word`. -/
def Sha2.round (sha : Sha2 w) (s : HashState w) (word : Bits w) : HashState w :=
  let t1 := s.h + sha.bigSigma1 s.e + selectBits s.e s.f s.g + word
  let t2 := sha.bigSigma0 s.a + majority s.a s.b s.c
  ⟨t1 + t2, s.a, s.b, s.c, s.d + t1, s.e, s.f, s.g⟩

def Sha2.twoRounds (sha : Sha2 w) (cdgh abef words : Bits (4 * w)) : Bits (4 * w) :=
  let start := HashState.ofRegisters w abef cdgh
  (sha.round (sha.round start (words.lane w 0)) (words.lane w 1)).abef

/-- `msg1` combines the words 16 and 15 places back; `msg2` brings in the word 2 places back. -/
def Sha2.schedule (sha : Sha2 w) (old src : Bits (4 * w)) : ScheduleStep → Bits (4 * w)
  | .msg1 => zipLanes w (fun x y => x + sha.smallSigma0 y) old (Bits.slice (src ++ old) w (4 * w))
  | .msg2 => recurrence (fun window x => x + sha.smallSigma1 (window.lane w 2)) src old

def ShaOp.apply (old src words : Bits 128) : ShaOp → Bits 128
  | .sha1msg step => Sha1.schedule old src step
  | .sha1nexte => Sha1.addNextE old src
  | .sha1rnds4 stage => Sha1.fourRounds stage old src
  | .sha256msg step => sha256.schedule old src step
  | .sha256rnds2 => sha256.twoRounds old src words

end X86.Insn
