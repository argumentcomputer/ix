-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Arith.Crypto.Aes
public import X86.Arith.Crypto.Sha
public import X86.Arith.Crypto.Sm
public import X86.Insn.Simd.VecOperand
public import X86.Arith.Crypto.Galois

/-! Cryptography. -/

@[expose] public section
namespace X86.Insn
open Sem

/-- Each 128-bit block is computed on its own. -/
def Unmasked.runBlocks (v : Unmasked) (f : (left right : Bits 128) → Bits 128) : Sem Unit :=
  v.operands.run Shape.faultSuppression fun _ _ left right => zipLanes 128 f left right

def readShaSource (src : VecMem) : Sem (Bits 128) := do
  if ← quirk .shaAcceptsMisaligned then readUnaligned 128 src
  else readSource (.whole .legacy .v128 .b64) 128 src.source

def Crypto.run : Crypto → Sem Unit
  | .aes round v => v.runBlocks fun state key => round.apply state ^^^ key
  | .aesimc encoding dst src => runAt encoding .v128 dst dst src fun _ _ x => Aes.invMixColumns x
  | .aeskeygenassist encoding dst src roundConstant =>
    runAt encoding .v128 dst dst src fun _ _ x => mapLanes 64 (Aes.keyWords roundConstant) x
  | .sha op dst src => do
    writeVec .legacy dst (op.apply (← readVec 128 dst) (← readShaSource src) (← readVec 128 xmm0))
  | .sha512msg step dst src =>
    runAt .vex .v256 dst dst (.reg src) fun old _ x => sha512.schedule old x step
  | .sha512rnds2 dst left right => runAt .vex .v256 dst left (.reg right) sha512.twoRounds
  | .sm3 op dst left right => runAt .vex .v128 dst left right fun old x y => op.apply old x y
  | .sm4 op v => v.runBlocks (recurrence op.round)
  | .pclmulqdq v leftHalf rightHalf =>
    v.runBlocks fun x y => Polynomial.mul (x.lane 64 leftHalf.index) (y.lane 64 rightHalf.index)
  | .gf2p8mulb v =>
    (v.operands VecMem.source .b8).run Shape.faultSuppression fun _ _ x y => zipLanes 8 Aes.mul x y
  | .gf2p8affine input v constant =>
    (v.operands id .b8).run (Shape.allLanesOf .b64) fun _ _ xs matrices =>
      zipLanes 64 (input.transform constant) xs matrices

end X86.Insn
