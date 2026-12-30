-- Copyright (c) 2016 Intel Corporation
-- Copyright (c) 2019 Intel Corporation
-- Copyright (c) 2020 Intel Corporation
-- Copyright (c) 2021 Intel Corporation
-- Copyright (c) 2022 Intel Corporation
-- Copyright (c) 2023 Intel Corporation
-- Copyright (c) 2024 Intel Corporation
--
--   Licensed under the Apache License, Version 2.0 (the "License");
--   you may not use this file except in compliance with the License.
--   You may obtain a copy of the License at
--
--       http://www.apache.org/licenses/LICENSE-2.0
--
--   Unless required by applicable law or agreed to in writing, software
--   distributed under the License is distributed on an "AS IS" BASIS,
--   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
--   See the License for the specific language governing permissions and
--   limitations under the License.
-- Modified by Anthropic, 2026-12-13
module

public import X86.Encode.SimdField

/-! Forms of cryptographic instructions.

Modified from the data files of Intel XED, Copyright (c) 2016-2024 Intel Corporation (NOTICE). -/

@[expose] public section
namespace X86.Encode
open Insn Decode

/-- `narrow` is the feature for 128 bits, and `wide` for 256-bit VEX and for EVEX. -/
def blockwise (narrow wide : Feature) : List Encodings :=
  [sse [narrow], vex128 [narrow, .avx] .wig, vex256 [wide] .wig, evex [wide] .wig .fullMem]

def galois (w : WBit) (t : TupleType) : List Encodings :=
  [sse [.gfni], vex [.gfni, .avx] w, evex [.gfni] w t]

def cryptoForms : Crypto → List Form
  | .aes .aesenc x => vector .p66 0x0F38DC (blockwise .aes .vaes) [unmasked x]
  | .aes .aesenclast x => vector .p66 0x0F38DD (blockwise .aes .vaes) [unmasked x]
  | .aes .aesdec x => vector .p66 0x0F38DE (blockwise .aes .vaes) [unmasked x]
  | .aes .aesdeclast x => vector .p66 0x0F38DF (blockwise .aes .vaes) [unmasked x]
  | .aesimc e dst src =>
    vector .p66 0x0F38DB [sse [.aes], vex128 [.aes, .avx] .wig] [encoding e, vecReg dst, vecMem src]
  | .aeskeygenassist e dst src roundConstant =>
    vector .p66 0x0F3ADF [sse [.aes], vex128 [.aes, .avx] .wig]
      [encoding e, vecReg dst, vecMem src, imm8 roundConstant]
  | .sha (.sha1msg .msg1) dst src =>  -- SHA1MSG1
    vector .np 0x0F38C9 [sse [.sha]] [vecMem src, vecReg dst]
  | .sha (.sha1msg .msg2) dst src =>  -- SHA1MSG2
    vector .np 0x0F38CA [sse [.sha]] [vecMem src, vecReg dst]
  | .sha .sha1nexte dst src => vector .np 0x0F38C8 [sse [.sha]] [vecMem src, vecReg dst]
  | .sha (.sha256msg .msg1) dst src =>  -- SHA256MSG1
    vector .np 0x0F38CC [sse [.sha]] [vecMem src, vecReg dst]
  | .sha (.sha256msg .msg2) dst src =>  -- SHA256MSG2
    vector .np 0x0F38CD [sse [.sha]] [vecMem src, vecReg dst]
  | .sha .sha256rnds2 dst src => vector .np 0x0F38CB [sse [.sha]] [vecMem src, vecReg dst]
  | .sha (.sha1rnds4 stage) dst src =>
    vector .np 0x0F3ACC [sse [.sha]] [vecMem src, sha1Stage stage, vecReg dst]
  | .sha512msg .msg1 dst src =>  -- VSHA512MSG1
    vector .pF2 0x0F38CC [vex256 [.sha512, .avx] .w0] [vecReg dst, vecRm src]
  | .sha512msg .msg2 dst src =>  -- VSHA512MSG2
    vector .pF2 0x0F38CD [vex256 [.sha512, .avx] .w0] [vecReg dst, vecRm src]
  | .sha512rnds2 dst left right =>  -- VSHA512RNDS2
    vector .pF2 0x0F38CB [vex256 [.sha512, .avx] .w0] [vecReg dst, vvvvVec left, vecRm right]
  | .sm3 (.msg .msg1) dst left right =>  -- VSM3MSG1
    vector .np 0x0F38DA [vex128 [.sm3, .avx] .w0] [vecMem right, vecReg dst, vvvvVec left]
  | .sm3 (.msg .msg2) dst left right =>  -- VSM3MSG2
    vector .p66 0x0F38DA [vex128 [.sm3, .avx] .w0] [vecMem right, vecReg dst, vvvvVec left]
  | .sm3 (.rnds2 pair) dst left right =>  -- VSM3RNDS2
    vector .p66 0x0F3ADE [vex128 [.sm3, .avx] .w0]
      [vecMem right, imm8 (byte (2 * pair.toNat)), vecReg dst, vvvvVec left]
  | .sm4 .key4 x =>  -- VSM4KEY4
    vector .pF3 0x0F38DA [vex [.sm4, .avx] .w0, evex [.sm4, .avx10] .w0 .fullMem] [unmasked x]
  | .sm4 .rnds4 x =>  -- VSM4RNDS4
    vector .pF2 0x0F38DA [vex [.sm4, .avx] .w0, evex [.sm4, .avx10] .w0 .fullMem] [unmasked x]
  | .pclmulqdq x left right =>
    vector .p66 0x0F3A44 (blockwise .pclmulqdq .vpclmulqdq)
      [unmasked x, imm8 (byte (left.index + 16 * right.index))]
  | .gf2p8mulb x => vector .p66 0x0F38CF (galois .w0 .fullMem) [packed vecMem x]
  | .gf2p8affine .plain x constant =>  -- GF2P8AFFINEQB
    vector .p66 0x0F3ACE (galois .w1 (.full 8)) [packed vecSource x, imm8 constant]
  | .gf2p8affine .fieldInverse x constant =>  -- GF2P8AFFINEINVQB
    vector .p66 0x0F3ACF (galois .w1 (.full 8)) [packed vecSource x, imm8 constant]

end X86.Encode
