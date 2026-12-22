-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Syntax.General

/-! Instructions on vector, mask and tile registers. -/

@[expose] public section
namespace X86.Insn

/-! ## What lanes hold -/

/-- The width of a lane and, from 32 bits, whether the mnemonic names integers (VMOVDQA32) or floats
(MOVAPS). Both give the same result. -/
inductive Lane | b8 | b16 | b32 | b64 | single | double

inductive Lane32Up | b32 | b64 | single | double

/-- Integers or floats, as in `Lane`, where the width is fixed. -/
inductive Domain | int | float

inductive SsePrecision | single | double

/-! ## Vector moves, widening and narrowing, gathers and scatters -/

/-- A narrow and a wide lane: byte, word, doubleword or quadword. -/
inductive Widths | bw | bd | bq | wd | wq | dq

inductive Narrowing
  | truncate
  | saturate (sign : Sign)

inductive SimdMove
  /-- With `movStore`: MOVAPS, MOVUPS, MOVDQA, MOVDQU and their variants. -/
  | mov (alignment : Alignment) (lane : Lane) (form : VecForm Masking) (dst : VReg) (src : VecMem)
  | movStore (alignment : Alignment) (lane : Lane) (form : VecForm (Option Writemask))
      (dst : Address) (src : VReg)
  | lddqu (form : VecForm Empty) (dst : VReg) (src : Address)
  | vmovrs (lane : Size) (length : Length) (masking : Masking) (dst : VReg) (src : Address)
  | movntdq (form : VecForm Unit) (dst : Address) (src : VReg)
  /-- MOVNTPS and MOVNTPD. -/
  | movntp (precision : SsePrecision) (form : VecForm Unit) (dst : Address) (src : VReg)
  | movntdqa (form : VecForm Unit) (dst : VReg) (src : Address)
  /-- MOVNTSS and MOVNTSD. -/
  | movntScalar (lane : Size32Up) (dst : Address) (src : VReg)
  /-- With `movToInt`: VMOVW, MOVD and MOVQ. A vector destination's other lanes become zero. -/
  | movFromInt (encoding : Encoding) (lane : Size16Up) (dst : VReg) (src : GprMem)
  | movToInt (encoding : Encoding) (lane : Size16Up) (dst : GprMem) (src : VReg)
  /-- VMOVW, VMOVD and MOVQ between vector registers. -/
  | movLowest (encoding : Encoding) (lane : Size16Up) (dst src : VReg)
  /-- With `movScalarLoad` and `movScalarStore`: VMOVSH, MOVSS and MOVSD. -/
  | movScalar (lane : Size16Up) (operands : Merged Masking VReg)
  /-- The other lanes become zero. -/
  | movScalarLoad (lane : Size16Up) (form : ScalarForm Masking) (dst : VReg) (src : Address)
  | movScalarStore (lane : Size16Up) (form : ScalarForm (Option Writemask)) (dst : Address)
      (src : VReg)
  /-- With `movHalfStore`: MOVLPS, MOVHPS, MOVLPD and MOVHPD. MOVHLPS and MOVLHPS read the other
  half of a register. -/
  | movHalf (precision : SsePrecision) (half : Half) (operands : Merged Unit VecMem)
  | movHalfStore (precision : SsePrecision) (half : Half) (encoding : Encoding) (dst : Address)
      (src : VReg)
  | movddup (operands : Unary VecMem)
  /-- MOVSLDUP and MOVSHDUP. -/
  | duplicateHalf (half : Half) (operands : Unary VecMem)
  | pinsr (lane : Size) (operands : Merged Unit GprMem) (index : Bits 8)
  | pextr (encoding : Encoding) (lane : Size) (dst : GprMem) (src : VReg) (index : Bits 8)
  | extractps (encoding : Encoding) (dst : GprMem) (src : VReg) (index : Bits 8)
  | insertps (operands : Merged Unit VecMem) (srcIndex dstIndex : Bits 2) (zeroed : Bits 4)
  /-- VINSERTF128, VINSERTI32X4 and the like. -/
  | vinsert (lane : Lane32Up) (block : VexLength) (operands : Packed VecMem) (index : Bits 8)
  /-- VEXTRACTF128, VEXTRACTI32X4 and the like. -/
  | vextract (lane : Lane32Up) (block : VexLength) (operands : VecDest) (index : Bits 8)
  /-- EXTRQ and INSERTQ move a bit field within the low 64 bits. -/
  | extrq (dst control : VReg)
  | extrqImm (dst : VReg) (length index : Bits 6)
  | insertq (dst src : VReg)
  | insertqImm (dst src : VReg) (length index : Bits 6)
  /-- PMOVZX and PMOVSX. -/
  | widen (sign : Sign) (widths : Widths) (operands : Unary VecMem)
  /-- VPMOVQD, VPMOVSQD, VPMOVUSQD and the like. -/
  | narrow (narrowing : Narrowing) (widths : Widths) (operands : VecDest)
  /-- With `pmovmskb`: the sign bits of the lanes. -/
  | movmsk (lane : Size32Up) (form : VecForm Empty) (dst : Gpr) (src : VReg)
  | pmovmskb (form : VecForm Empty) (dst : Gpr) (src : VReg)
  /-- A non-temporal store, at the address in RDI, of the bytes whose sign bit is set in `mask`. -/
  | maskmovdqu (encoding : Encoding) (seg : Seg) (addressSize : Size16Up) (src mask : VReg)
  /-- With `vmaskmovStore`: VMASKMOV and VPMASKMOV. The sign bits of `mask` select the lanes. -/
  | vmaskmovLoad (lane : Lane32Up) (length : VexLength) (dst mask : VReg) (src : Address)
  | vmaskmovStore (lane : Lane32Up) (length : VexLength) (dst : Address) (mask src : VReg)
  | vgatherVex (lane : Lane32Up) (index : Size32Up) (length : VexLength) (dst : VReg)
      (src : Vsib) (mask : VReg)
  | vgather (lane : Lane32Up) (index : Size32Up) (length : Length) (dst : VReg)
      (src : Vsib) (mask : Writemask)
  | vscatter (lane : Lane32Up) (index : Size32Up) (length : Length) (dst : Vsib)
      (src : VReg) (mask : Writemask)

/-! ## MMX moves -/

inductive MmxMove
  /-- With `movToInt`: MOVD and MOVQ. -/
  | movFromInt (size : Size32Up) (dst : MReg) (src : GprMem)
  | movToInt (size : Size32Up) (dst : GprMem) (src : MReg)
  | movq (dst src : MReg)
  | movq2dq (dst : VReg) (src : MReg)
  | movdq2q (dst : MReg) (src : VReg)
  | movntq (dst : Address) (src : MReg)
  | pinsrw (dst : MReg) (src : GprMem) (index : Bits 8)
  | pextrw (dst : Gpr) (src : MReg) (index : Bits 8)
  | pmovmskb (dst : Gpr) (src : MReg)
  | maskmovq (seg : Seg) (addressSize : Size16Up) (src mask : MReg)

/-! ## Integer arithmetic and logic on lanes -/

inductive PackedOp
  | padd | psub | pand | pandn | por | pxor | pmull
  /-- The unsigned average, rounded up. -/
  | pavg
  | padds (sign : Sign)
  | psubs (sign : Sign)
  | pmin (sign : Sign)
  | pmax (sign : Sign)
  | pmulh (sign : Sign)
  /-- PMULHRSW: the rounded product of two fixed-point fractions. -/
  | pmulhrs
  /-- PMULDQ and PMULUDQ: the full product of the low halves. -/
  | pmuldq (sign : Sign)
  /-- PSIGN: the left lane times the sign of the right. -/
  | psign
  /-- Each lane has its own count. -/
  | shiftv (op : ShiftOp)

inductive LogicOp | and | andn | or | xor
inductive PackedUnaryOp | pabs | vplzcnt | vpopcnt | vbitrev
inductive PairwiseOp | phaddw | phaddd | phaddsw | phsubw | phsubd | phsubsw
inductive PmaddOp | pmaddwd | pmaddubsw
inductive SlidingSumOp | mpsadbw | vdbpsadbw
inductive Overflow | wrap | saturate
inductive BitSum | or | xor

/-- The operands of a shift by a constant. Only the EVEX form reads memory. -/
inductive Shifted
  | mmx (dst : MReg)
  | legacy (dst : VReg)
  | vex (length : VexLength) (dst src : VReg)
  | evex (length : Length) (masking : Masking) (dst : VReg) (src : VecSource)

inductive SimdInt
  | binary (op : PackedOp) (lane : Size) (operands : OrMmx (Packed VecSource))
  /-- ANDPS, ANDNPS, ORPS, XORPS and their PD forms. -/
  | floatLogic (op : LogicOp) (precision : SsePrecision) (operands : Packed VecSource)
  | unary (op : PackedUnaryOp) (lane : Size) (operands : OrMmx (Unary VecSource))
  /-- Combines neighbouring lanes of each source. -/
  | horizontal (op : PairwiseOp) (operands : OrMmx (Packed Empty))
  /-- One count for every lane, in the low 64 bits of the right source. -/
  | shift (op : PlainShift) (lane : Size16Up) (operands : OrMmx (Packed VecMem))
  | shiftImm (op : ShiftOp) (lane : Size16Up) (operands : Shifted) (count : Bits 8)
  /-- VPSHLDV and VPSHRDV: `dst` is shifted, `left` fills and `right` holds the counts. -/
  | doubleShift (direction : Direction) (lane : Size16Up) (operands : Packed VecSource)
  /-- VPSHLD and VPSHRD: `left` is shifted and `right` fills. -/
  | doubleShiftImm (direction : Direction) (lane : Size16Up) (operands : Packed VecSource)
      (count : Bits 8)
  /-- Each lane is the sum of two products of half-width elements. -/
  | pmadd (op : PmaddOp) (operands : OrMmx (Packed VecMem))
  | psadbw (operands : OrMmx Unmasked)
  /-- Sums of byte differences between a fixed and a sliding group of four. -/
  | slidingSum (op : SlidingSumOp) (operands : Packed VecMem) (control : Bits 8)
  /-- VPDPBUSD and its variants: dot products added to the 32-bit lanes of `dst`. -/
  | vpdp (element : Size16Down) (leftSign rightSign : Sign) (overflow : Overflow)
      (operands : Packed VecSource)
  | vpmadd52 (half : Half) (operands : Packed VecSource)
  /-- Multiply 16 by 16 bit matrices and add to `dst` in each 256 bits, with `sum` as addition. -/
  | vbmac (sum : BitSum) (operands : Unmasked)
  | vpternlog (lane : Size32Up) (operands : Packed VecSource) (table : Bits 8)
  | phminposuw (encoding : Encoding) (dst : VReg) (src : VecMem)

/-! ## Comparison of integer lanes and strings -/

/-- Less and greater compare signed lanes, below and above unsigned ones. Lanes overlap if a bit
is set in both. -/
inductive IntPredicate
  | equal | notEqual | less | lessOrEqual | greater | greaterOrEqual
  | below | belowOrEqual | above | aboveOrEqual | never | always | overlap | disjoint

inductive StrLength
  /-- Up to the first zero character. -/
  | implicit
  /-- The absolute value of RAX for the left string and RDX for the right, read at `size`. -/
  | explicit (size : Size32Up)

/-- How each position of the right string is tested against the left string. -/
inductive Aggregation
  | equalAny
  /-- The left string lists lower and upper bounds in turn. -/
  | ranges (sign : Sign)
  | equalEach
  | equalOrdered

/-- Negate no result, every result, or those inside the right string. -/
inductive Polarity | positive | negative | maskedNegative

/-- An index goes to ECX and a mask to XMM0. -/
inductive StrOutput | firstIndex | lastIndex | bitMask | charMask

structure StrCompare where
  char : Size16Down
  length : StrLength
  aggregation : Aggregation
  polarity : Polarity
  output : StrOutput

inductive SimdCompare
  /-- Here and in `pcmpgt` a lane becomes all ones or zero. -/
  | pcmpeq (lane : Size) (operands : OrMmx (Packed Empty))
  | pcmpgt (lane : Size) (operands : OrMmx (Packed Empty))
  /-- VPCMP, VPCMPU, VPTESTM, VPTESTNM, and VPCMPEQ and VPCMPGT in EVEX. -/
  | vpcmp (predicate : IntPredicate) (lane : Size) (operands : MaskOperands VecSource)
  | ptest (form : VecForm Empty) (left : VReg) (right : VecMem)
  | vtest (lane : Size32Up) (length : VexLength) (left : VReg) (right : VecMem)
  | vpconflict (lane : Size32Up) (operands : Unary VecSource)
  /-- Writes mask registers `2 * pair` and `2 * pair + 1`. -/
  | vp2intersect (lane : Size32Up) (length : Length) (pair : Bits 2) (left : VReg)
      (right : VecSource)
  /-- PCMPESTRI, PCMPESTRM, PCMPISTRI and PCMPISTRM. -/
  | pcmpstr (encoding : Encoding) (left : VReg) (right : VecMem) (control : StrCompare)

/-! ## Rearranging lanes -/

/-- PSHUFW is `pshuflw` on MMX. -/
inductive ShuffleOp | pshuflw | pshufhw | pshufd | vpermilps | vpermilpd | vpermq | vpermpd

inductive VpermOp | vperm | vpermi2 | vpermt2

inductive PackSize | wb | dw

/-- The sign bits of `selector` choose between the sources. In SSE it is XMM0. -/
inductive SignBlend
  | legacy (dst : VReg) (right : VecMem)
  | vex (length : VexLength) (dst left : VReg) (right : VecMem) (selector : VReg)

inductive SimdShuffle
  /-- `sign` is that of the results; the sources are signed. -/
  | pack (sign : Sign) (size : PackSize) (operands : OrMmx (Packed VecSource))
  | unpck (half : Half) (lane : Lane) (operands : OrMmx (Packed VecSource))
  | shuffle (op : ShuffleOp) (operands : OrMmx (Unary VecSource)) (control : Bits 8)
  /-- SHUFPS and SHUFPD. -/
  | shufp (lane : Size32Up) (operands : Packed VecSource) (control : Bits 8)
  /-- VSHUFF32X4, VSHUFI64X2 and the like. -/
  | vshuf (lane : Lane32Up) (operands : Packed VecSource) (control : Bits 8)
  /-- VPERM2F128 and VPERM2I128. -/
  | vperm2 (domain : Domain) (dst left : VReg) (right : VecMem) (control : Bits 8)
  | pshufb (operands : OrMmx (Packed VecMem))
  /-- VPERMILPS and VPERMILPD with a vector of indices. -/
  | vpermil (lane : Size32Up) (operands : Packed VecSource)
  /-- A vector of indices into one or two whole vectors. -/
  | vperm (op : VpermOp) (lane : Lane) (operands : Packed VecSource)
  | vpmultishiftqb (operands : Packed VecSource)
  | vpshufbitqmb (operands : MaskOperands VecMem)
  | palignr (operands : OrMmx (Packed VecMem)) (count : Bits 8)
  | valign (lane : Size32Up) (operands : Packed VecSource) (count : Bits 8)
  /-- PSLLDQ and PSRLDQ. -/
  | shiftBytes (direction : Direction) (operands : Shifted) (count : Bits 8)
  /-- PBLENDW, VPBLENDD, BLENDPS and BLENDPD. -/
  | blend (lane : Lane) (operands : Packed Empty) (control : Bits 8)
  | blendv (lane : Size) (operands : SignBlend)
  /-- The mask chooses between the sources. -/
  | vblendm (lane : Lane) (operands : Packed VecSource)
  | vbroadcast (lane : Lane) (operands : Unary VecMem)
  | vpbroadcastGpr (lane : Size) (length : Length) (masking : Masking) (dst : VReg) (src : GprMem)
  | vbroadcast32x2 (domain : Domain) (length : Length) (masking : Masking) (dst : VReg)
      (src : VecMem)
  /-- VBROADCASTF128, VBROADCASTI32X4 and the like. -/
  | vbroadcastBlock (lane : Lane32Up) (block : VexLength) (form : VecForm Masking) (dst : VReg)
      (src : Address)
  | vcompress (lane : Lane) (operands : VecDest)
  | vexpand (lane : Lane) (length : Length) (masking : Masking) (dst : VReg) (src : VecMem)

/-! ## Mask registers -/

inductive MaskMove
  | copy (dst src : KReg)
  | fromGpr (dst : KReg) (src : Gpr)
  | toGpr (dst : Gpr) (src : KReg)
  | fromMem (dst : KReg) (src : Address)
  | toMem (dst : Address) (src : KReg)

inductive MaskOp | kadd | kand | kandn | kor | kxnor | kxor

/-- `size` is the low part of a mask register that is used; a write clears the rest. -/
inductive Opmask
  | kmov (size : Size) (operands : MaskMove)
  /-- KADD, KAND, KANDN, KOR, KXNOR and KXOR. -/
  | binary (op : MaskOp) (size : Size) (dst left right : KReg)
  | knot (size : Size) (dst src : KReg)
  | kshift (direction : Direction) (size : Size) (dst src : KReg) (count : Bits 8)
  | kunpck (half : Size32Down) (dst high low : KReg)
  | ktest (size : Size) (left right : KReg)
  | kortest (size : Size) (left right : KReg)
  /-- VPMOVB2M to VPMOVQ2M. -/
  | signsToMask (lane : Size) (length : Length) (dst : KReg) (src : VReg)
  /-- VPMOVM2B to VPMOVM2Q. -/
  | maskToLanes (lane : Size) (length : Length) (dst : VReg) (src : KReg)
  | vpbroadcastmb2q (length : Length) (dst : VReg) (src : KReg)
  | vpbroadcastmw2d (length : Length) (dst : VReg) (src : KReg)

/-! ## Floating-point arithmetic and comparison -/

inductive FloatOp | add | sub | mul | div | min | max

/-- Arithmetic on `bfloat16` rounds to nearest and flushes denormals; MXCSR is not used. -/
inductive Precision | half | single | double | bfloat16

inductive IeeePrecision | half | single | double
inductive Format16 | half | bfloat16

/-- A quiet comparison raises invalid only on a signaling NaN; a signaling one, on any NaN. -/
inductive CompareKind | quiet | signaling

/-- The answer of a comparison for each way two floats can be related. -/
structure FloatPredicate where
  (less equal greater unordered : Bool)
  kind : CompareKind

/-- A product and a third term, either of which may be negated. -/
inductive FmaOp | fmadd | fmsub | fnmadd | fnmsub

/-- `fmaddsub` subtracts in even lanes and adds in odd ones; `fmsubadd` does the reverse. -/
inductive AlternatingOp | fmaddsub | fmsubadd

/-- The digits number the operands that are the two factors and the third term. -/
inductive FmaOrder | o132 | o213 | o231

/-- `vfcmulc` and `vfcmaddc` conjugate the right source. -/
inductive ComplexOp | vfmulc | vfcmulc | vfmaddc | vfcmaddc

inductive HorizontalOp | hadd | hsub

inductive SimdFloat
  | scalar (op : FloatOp) (precision : IeeePrecision) (operands : Scalar FloatScalar)
  | packed (op : FloatOp) (precision : Precision) (operands : Packed FloatSource)
  | sqrtScalar (precision : IeeePrecision) (operands : Scalar FloatScalar)
  | sqrtPacked (precision : Precision) (operands : Unary FloatSource)
  /-- The other lanes of `dst` are kept. -/
  | fmaScalar (op : FmaOp) (order : FmaOrder) (precision : IeeePrecision)
      (operands : Scalar FloatScalar)
  | fmaPacked (op : FmaOp) (order : FmaOrder) (precision : Precision)
      (operands : Packed FloatSource)
  | fmaAlternating (op : AlternatingOp) (order : FmaOrder) (precision : IeeePrecision)
      (operands : Packed FloatSource)
  /-- A lane is a pair of half-precision numbers, the real part first. -/
  | complexScalar (op : ComplexOp) (operands : Scalar FloatScalar)
  | complexPacked (op : ComplexOp) (operands : Packed FloatSource)
  | addsub (precision : SsePrecision) (operands : Packed Empty)
  /-- HADD and HSUB combine neighbouring lanes. -/
  | horizontal (op : HorizontalOp) (precision : SsePrecision) (operands : Packed Empty)
  /-- DPPS and DPPD sum the selected products of each 128 bits into the selected lanes. -/
  | dpp (precision : SsePrecision) (operands : Packed Empty) (products results : Bits 4)
  /-- VDPPHPS and VDPBF16PS. -/
  | dotPairs (format : Format16) (operands : Packed VecSource)
  | cmpScalar (predicate : FloatPredicate) (precision : SsePrecision) (operands : Scalar Empty)
  | cmpPacked (predicate : FloatPredicate) (precision : SsePrecision) (operands : Packed Empty)
  | cmpScalarToMask (predicate : FloatPredicate) (precision : IeeePrecision)
      (mask : Option Writemask) (dst : KReg) (left : VReg) (right : FloatScalar)
  | cmpPackedToMask (predicate : FloatPredicate) (precision : Precision)
      (operands : MaskOperands FloatSource)
  /-- COMIS and UCOMIS. -/
  | comis (kind : CompareKind) (precision : Precision) (left : VReg) (right : ScalarSource)
  /-- VCOMX and VUCOMX, which also report in SF and OF. -/
  | vcomx (kind : CompareKind) (precision : IeeePrecision) (left : VReg) (right : FloatScalar)

/-! ## Rounding, scaling, decomposition, selection, classification and estimates of floats -/

inductive Inexact | reported | suppressed

/-- Rounding to a multiple of `2 ^ -places`. MXCSR gives the mode if `mode` does not. -/
structure RoundGrid where
  places : Bits 4
  mode : Option RoundMode
  inexact : Inexact

/-- Where a significand is put: [1, 2), [1/2, 2), [1/2, 1) or [3/4, 3/2). -/
inductive Interval | oneToTwo | halfToTwo | halfToOne | aroundOne

inductive SignKept | kept | cleared
inductive Negatives | allowed | invalid

inductive FloatUnaryOp
  /-- ROUND and VRNDSCALE. -/
  | round (grid : RoundGrid)
  /-- What rounding to the grid removes. -/
  | reduce (grid : RoundGrid)
  | getexp
  | getmant (interval : Interval) (sign : SignKept) (negatives : Negatives)

inductive RangeOp | min | max | minAbs | maxAbs
inductive RangeSign | left | selected | positive | negative

/-- The result when just one operand is a NaN. -/
inductive NanRule | nan | number

inductive FloatBinaryOp
  | scalef
  | range (op : RangeOp) (sign : RangeSign)
  | minmax (op : RangeOp) (sign : RangeSign) (rule : NanRule)
  /-- The right lane is a table of results, and `raises` a set of exceptions, by class of the left
  lane. -/
  | fixupimm (raises : Bits 8)

inductive EstimateOp | rcp | rsqrt

inductive SimdMath
  | unaryScalar (op : FloatUnaryOp) (precision : IeeePrecision) (operands : Scalar FloatScalar)
  | unaryPacked (op : FloatUnaryOp) (precision : Precision) (operands : Unary FloatSource)
  | binaryScalar (op : FloatBinaryOp) (precision : IeeePrecision) (operands : Scalar FloatScalar)
  | binaryPacked (op : FloatBinaryOp) (precision : Precision) (operands : Packed FloatSource)
  /-- The single-precision estimates of SSE. -/
  | estimateScalar (op : EstimateOp) (operands : Scalar Empty)
  | estimatePacked (op : EstimateOp) (operands : Unary Empty)
  /-- The estimates of AVX-512. -/
  | fineEstimateScalar (op : EstimateOp) (precision : IeeePrecision) (operands : Scalar VecMem)
  | fineEstimatePacked (op : EstimateOp) (precision : Precision) (operands : Unary VecSource)
  /-- `classes` is a set of kinds of number to test for. -/
  | fpclassScalar (precision : IeeePrecision) (mask : Option Writemask) (dst : KReg)
      (src : VecMem) (classes : Bits 8)
  | fpclassPacked (precision : Precision) (length : Length) (mask : Option Writemask) (dst : KReg)
      (src : VecSource) (classes : Bits 8)

/-! ## Conversion between number formats -/

/-- What becomes of the fractional part of a float: the CVT and CVTT mnemonics. -/
inductive Fraction | rounded | truncated

/-- In mnemonics PH, PS and PD are floats; W, DQ and QQ are integers, unsigned after a U. -/
inductive Conversion
  | float (src dst : IeeePrecision)
  | fromInt (sign : Sign) (src : Size16Up) (dst : IeeePrecision)
  | toInt (fraction : Fraction) (src : IeeePrecision) (sign : Sign) (dst : Size16Up)
  /-- VCVTTPS2DQS and the like: truncated, then the nearest integer that fits, or zero for NaN. -/
  | toSaturated (src : SsePrecision) (sign : Sign) (dst : Size32Up)
  /-- VCVTPS2IBS and the like: a saturated byte, zero-extended to the width of the source. -/
  | toByte (fraction : Fraction) (src : Precision) (sign : Sign)

/-- The 8-bit floats E5M2 and E4M3. -/
inductive Format8 | bf8 | hf8

/-- What infinity and numbers too large for the format become. -/
inductive TooLarge | notFinite | largest

/-- The 16-bit elements of memory that are read into 32-bit lanes. -/
inductive Elements | even | odd | broadcast

inductive SimdConvert
  | packed (conversion : Conversion) (operands : Unary FloatSource)
  | scalar (src dst : IeeePrecision) (operands : Scalar FloatScalar)
  /-- CVTSI2SD, VCVTUSI2SD and the like. -/
  | fromGpr (sign : Sign) (size : Size32Up) (precision : IeeePrecision)
      (operands : Merged Unit GprMem)
  /-- As `fromGpr`, with the rounding mode fixed by the instruction. -/
  | fromGprStatic (sign : Sign) (size : Size32Up) (precision : IeeePrecision) (mode : RoundMode)
      (dst left : VReg) (src : GprMem)
  /-- CVTSD2SI, VCVTSD2USI and the like. -/
  | toGpr (fraction : Fraction) (precision : IeeePrecision) (sign : Sign) (size : Size32Up)
      (dst : Gpr) (src : ScalarSource)
  /-- VCVTTSD2SIS and the like. -/
  | toGprSaturated (precision : SsePrecision) (sign : Sign) (size : Size32Up) (dst : Gpr)
      (src : FloatScalar)
  /-- CVTPI2PS and CVTPI2PD. -/
  | fromMmx (precision : SsePrecision) (dst : VReg) (src : MmxMem)
  /-- CVTPS2PI and CVTPD2PI. -/
  | toMmx (fraction : Fraction) (precision : SsePrecision) (dst : MReg) (src : VecMem)
  | vcvtph2ps (operands : Unary FloatScalar)
  /-- MXCSR gives the mode if the instruction does not. -/
  | vcvtps2ph (operands : VecDest) (mode : Option RoundMode)
  /-- The 512-bit form that reports no exception. -/
  | vcvtps2phSae (masking : Masking) (dst src : VReg) (mode : Option RoundMode)
  | vcvtneps2bf16 (operands : Unary VecSource)
  | vcvtne2ps2bf16 (operands : Packed VecSource)
  | vcvt2ps2phx (operands : Packed FloatSource)
  /-- VCVTPH2BF8, VCVTPH2HF8S and the like. -/
  | halfToFp8 (format : Format8) (tooLarge : TooLarge) (operands : Unary VecSource)
  /-- VCVT2PH2BF8 and the like. -/
  | halfPairToFp8 (format : Format8) (tooLarge : TooLarge) (operands : Packed VecSource)
  /-- VCVTBIASPH2BF8 and the like: bytes of the left source bias the rounding. -/
  | biasedToFp8 (format : Format8) (tooLarge : TooLarge) (operands : Packed VecSource)
  | vcvthf82ph (operands : Unary VecMem)
  /-- VCVTNEEPH2PS, VCVTNEOPH2PS, VBCSTNESH2PS and their BF16 versions. -/
  | loadSingles (format : Format16) (elements : Elements) (length : VexLength) (dst : VReg)
      (src : Address)

/-! ## Cryptography -/

inductive AesRound | aesenc | aesenclast | aesdec | aesdeclast

/-- The first and last steps of extending the message schedule of a hash by four words. -/
inductive ScheduleStep | msg1 | msg2

/-- A group of twenty rounds. -/
inductive Sha1Stage | first | second | third | fourth

inductive ShaOp
  | sha1msg (step : ScheduleStep)
  | sha1nexte
  | sha1rnds4 (stage : Sha1Stage)
  | sha256msg (step : ScheduleStep)
  /-- The message words are in XMM0. -/
  | sha256rnds2

inductive Sm3Op
  | msg (step : ScheduleStep)
  /-- Rounds `2 * pair` and `2 * pair + 1`. -/
  | rnds2 (pair : Bits 5)

inductive Sm4Op | key4 | rnds4

inductive AffineInput | plain | fieldInverse

inductive Crypto
  | aes (round : AesRound) (operands : Unmasked)
  | aesimc (encoding : Encoding) (dst : VReg) (src : VecMem)
  | aeskeygenassist (encoding : Encoding) (dst : VReg) (src : VecMem) (roundConstant : Bits 8)
  | sha (op : ShaOp) (dst : VReg) (src : VecMem)
  | sha512msg (step : ScheduleStep) (dst src : VReg)
  | sha512rnds2 (dst left right : VReg)
  | sm3 (op : Sm3Op) (dst left : VReg) (right : VecMem)
  | sm4 (op : Sm4Op) (operands : Unmasked)
  | pclmulqdq (operands : Unmasked) (leftHalf rightHalf : Half)
  | gf2p8mulb (operands : Packed VecMem)
  /-- GF2P8AFFINEQB and GF2P8AFFINEINVQB. -/
  | gf2p8affine (input : AffineInput) (operands : Packed VecSource) (constant : Bits 8)

/-! ## AMX tiles -/

/-- Row `i` is at `base + disp + i * stride`. -/
structure TileAddress where
  seg : Seg
  base : Option Gpr
  stride : Option Index
  disp : Bits 64
  addressSize : Size16Up

inductive TileProduct
  /-- TDPBSSD, TDPBSUD, TDPBUSD and TDPBUUD. -/
  | int8 (left right : Sign)
  /-- TDPBF16PS and TDPFP16PS, on pairs of 16-bit floats. -/
  | tdpbf16ps | tdpfp16ps
  /-- The real or imaginary part of a complex product. -/
  | tcmmrlfp16ps | tcmmimfp16ps
  /-- TDPBF8PS, TDPBHF8PS, TDPHBF8PS and TDPHF8PS. -/
  | fp8 (left right : Format8)

/-- What becomes of each 32-bit element of a row. -/
inductive RowConversion
  | tilemovrow | tcvtrowd2ps
  /-- TCVTROWPS2PHH, TCVTROWPS2BF16L and the like. The other half of the element is zero. -/
  | tcvtrowps2 (format : Format16) (half : Half)

/-- The suffix of the TILELOADD mnemonic. -/
inductive TileHint | none | t1 | rs | rst1

inductive Amx
  | ldtilecfg (src : Address)
  | sttilecfg (dst : Address)
  | tilerelease
  | tilezero (dst : TReg)
  /-- TILELOADD, TILELOADDRS and their T1 forms. -/
  | tileloadd (hint : TileHint) (dst : TReg) (src : TileAddress)
  | tilestored (dst : TileAddress) (src : TReg)
  /-- Add the matrix product of `left` and `right` to `dst`. -/
  | multiplyAdd (product : TileProduct) (dst left right : TReg)
  /-- The low four bits of `row` number the row. -/
  | rowToVector (conversion : RowConversion) (dst : VReg) (src : TReg) (row : RegImm .b32)

end X86.Insn
