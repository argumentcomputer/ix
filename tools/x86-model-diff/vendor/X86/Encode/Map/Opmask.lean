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

/-! Forms of instructions on mask registers.

Modified from the data files of Intel XED, Copyright (c) 2016-2024 Intel Corporation (NOTICE). -/

@[expose] public section
namespace X86.Encode
open Insn Decode

/-- The prefix and W give the size. `word` is the feature of the 16-bit form. -/
def maskSizes (code : Nat) (e : List Feature → WBit → Encodings) (word : Feature)
    (x : List Operands) : Size → List Form
  | .b8 => vector .p66 code [e [.avx512dq] .w0] x
  | .b16 => vector .np code [e [word] .w0] x
  | .b32 => vector .p66 code [e [.avx512bw] .w1] x
  | .b64 => vector .np code [e [.avx512bw] .w1] x

def maskGprSizes (code : Nat) (x : List Operands) : Size → List Form
  | .b8 => vector .p66 code [vexOrApx [.avx512dq] .w0] x
  | .b16 => vector .np code [vexOrApx [.avx512f] .w0] x
  | .b32 => vector .pF2 code [vexOrApx [.avx512bw] .size32] x
  | .b64 => vector .pF2 code [vexOrApx [.avx512bw] .size64] x

/-- KMOVB, KMOVW, KMOVD and KMOVQ. -/
def kmov : MaskMove → Size → List Form
  | .copy dst src => maskSizes 0x0F90 vexOrApx .avx512f [maskReg dst, maskRm src]
  | .fromMem dst src => maskSizes 0x0F90 vexOrApx .avx512f [maskReg dst, mem src]
  | .toMem dst src => maskSizes 0x0F91 vexOrApx .avx512f [mem dst, maskReg src]
  | .fromGpr dst src => maskGprSizes 0x0F92 [maskReg dst, rmGpr src]
  | .toGpr dst src => maskGprSizes 0x0F93 [regGpr dst, maskRm src]

def maskOp : MaskOp → List Operands → Size → List Form
  | .kadd => maskSizes 0x0F4A vex256 .avx512dq  -- KADDB KADDW KADDD KADDQ
  | .kand => maskSizes 0x0F41 vex256 .avx512f  -- KANDB KANDW KANDD KANDQ
  | .kandn => maskSizes 0x0F42 vex256 .avx512f  -- KANDNB KANDNW KANDND KANDNQ
  | .kor => maskSizes 0x0F45 vex256 .avx512f  -- KORB KORW KORD KORQ
  | .kxnor => maskSizes 0x0F46 vex256 .avx512f  -- KXNORB KXNORW KXNORD KXNORQ
  | .kxor => maskSizes 0x0F47 vex256 .avx512f  -- KXORB KXORW KXORD KXORQ

def kshift (x : List Operands) : Direction → Size → List Form
  | .left, .b8 => vector .p66 0x0F3A32 [vex128 [.avx512dq] .w0] x  -- KSHIFTLB
  | .left, .b16 => vector .p66 0x0F3A32 [vex128 [.avx512f] .w1] x  -- KSHIFTLW
  | .left, .b32 => vector .p66 0x0F3A33 [vex128 [.avx512bw] .w0] x  -- KSHIFTLD
  | .left, .b64 => vector .p66 0x0F3A33 [vex128 [.avx512bw] .w1] x  -- KSHIFTLQ
  | .right, .b8 => vector .p66 0x0F3A30 [vex128 [.avx512dq] .w0] x  -- KSHIFTRB
  | .right, .b16 => vector .p66 0x0F3A30 [vex128 [.avx512f] .w1] x  -- KSHIFTRW
  | .right, .b32 => vector .p66 0x0F3A31 [vex128 [.avx512bw] .w0] x  -- KSHIFTRD
  | .right, .b64 => vector .p66 0x0F3A31 [vex128 [.avx512bw] .w1] x  -- KSHIFTRQ

def kunpck (x : List Operands) : Size32Down → List Form
  | .b8 => vector .p66 0x0F4B [vex256 [.avx512f] .w0] x  -- KUNPCKBW
  | .b16 => vector .np 0x0F4B [vex256 [.avx512bw] .w0] x  -- KUNPCKWD
  | .b32 => vector .np 0x0F4B [vex256 [.avx512bw] .w1] x  -- KUNPCKDQ

def signsToMask (x : List Operands) : Size → List Form
  | .b8 => vector .pF3 0x0F3829 [evex [.avx512bw] .w0 .fullMem] x  -- VPMOVB2M
  | .b16 => vector .pF3 0x0F3829 [evex [.avx512bw] .w1 .fullMem] x  -- VPMOVW2M
  | .b32 => vector .pF3 0x0F3839 [evex [.avx512dq] .w0 (.full 4)] x  -- VPMOVD2M
  | .b64 => vector .pF3 0x0F3839 [evex [.avx512dq] .w1 (.full 8)] x  -- VPMOVQ2M

def maskToLanes (x : List Operands) : Size → List Form
  | .b8 => vector .pF3 0x0F3828 [evex [.avx512bw] .w0 .fullMem] x  -- VPMOVM2B
  | .b16 => vector .pF3 0x0F3828 [evex [.avx512bw] .w1 .fullMem] x  -- VPMOVM2W
  | .b32 => vector .pF3 0x0F3838 [evex [.avx512dq] .w0 (.full 4)] x  -- VPMOVM2D
  | .b64 => vector .pF3 0x0F3838 [evex [.avx512dq] .w1 (.full 8)] x  -- VPMOVM2Q

def opmaskForms : Opmask → List Form
  | .kmov sz x => kmov x sz
  | .binary o sz dst left right => maskOp o [maskReg dst, vvvvMask left, maskRm right] sz
  | .knot sz dst src =>  -- KNOTB KNOTW KNOTD KNOTQ
    maskSizes 0x0F44 vex128 .avx512f [maskReg dst, maskRm src] sz
  | .kshift o sz dst src count => kshift [maskReg dst, maskRm src, imm8 count] o sz
  | .kunpck half dst high low => kunpck [maskReg dst, vvvvMask high, maskRm low] half
  | .ktest sz left right =>  -- KTESTB KTESTW KTESTD KTESTQ
    maskSizes 0x0F99 vex128 .avx512dq [maskReg left, maskRm right] sz
  | .kortest sz left right =>  -- KORTESTB KORTESTW KORTESTD KORTESTQ
    maskSizes 0x0F98 vex128 .avx512f [maskReg left, maskRm right] sz
  | .signsToMask lane l dst src => signsToMask [length l, maskReg dst, vecRm src] lane
  | .maskToLanes lane l dst src => maskToLanes [length l, vecReg dst, maskRm src] lane
  | .vpbroadcastmb2q l dst src =>
    vector .pF3 0x0F382A [evex [.avx512cd] .w1 .fullMem] [length l, vecReg dst, maskRm src]
  | .vpbroadcastmw2d l dst src =>
    vector .pF3 0x0F383A [evex [.avx512cd] .w0 .fullMem] [length l, vecReg dst, maskRm src]

end X86.Encode
